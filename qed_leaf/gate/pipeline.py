"""The Verify Gate pipeline (StandaloneBackend path).

Order, every step appending to the Evidence:

 1. resolve profile, verify digest against the protected index
 2. verify the tool manifest (versions, hashes, dependency olean digests, Lake capabilities, sandbox)
 3. snapshot the candidate; refuse artifacts; note pin files
 4. snapshot the protected specification; compare digest with the profile
 5. assemble a fresh workspace; build protected then candidate in the sandbox
 6. export the protected and the candidate module with the pinned exporter; hash; parse;
    scan the candidate for `[init]` declarations without executing them — if there are any, no driver
    imports the candidate (red team r18)
 7. in-house checks from the two exports: statement-match, definition-hole, protected-audit
 8. the remaining checkers (leanchecker replay; con-leche; external kernels; vacuity probe)
 9. audit both trust ledgers from the export + the Lean adapter (pattern-aware, declared trust recorded)
10. evaluate obligations
11. Policy.decide (Lean executable; Python pre-check for early labelling)
12. emit a content-addressed certificate
"""
from __future__ import annotations

import json
import os
import shutil
import uuid
from datetime import datetime, timezone
from pathlib import Path

from .. import __version__
from ..model import pattern_matches
from ..store import Store
from . import export as export_mod
from . import manifest as manifest_mod
from . import outcome, policy, profile as profile_mod, workspace
from .contract import BackendResult, truncate
from .decide import explain
from .evidence import Evidence
from .hashing import digest_bytes, digest_file, digest_json
from .runner import Limits, ProcessRecord, SandboxSpec, run

CORE_MODULE_PREFIXES = ("Init", "Std", "Lean", "Lake")
PACKAGE_ROOT = Path(__file__).resolve().parent.parent


class GateRun:
    def __init__(self, profile_path: Path, protected_root: Path, candidate_dir: Path, output_dir: Path,
                 env: dict | None = None, backend: str | None = None):
        self.profile_path = Path(profile_path)
        self.protected_root = Path(protected_root).resolve()
        self.candidate_dir = Path(candidate_dir).resolve()
        self.output_dir = Path(output_dir).resolve()
        self.env = dict(os.environ if env is None else env)
        self.invocation = uuid.uuid4().hex
        self.started = datetime.now(timezone.utc)
        self.run_dir = self.output_dir / "runs" / self.invocation
        self.run_dir.mkdir(parents=True, exist_ok=True)
        self.profile: profile_mod.Profile | None = None
        self.manifest: manifest_mod.ToolManifest | None = None
        self.evidence: Evidence | None = None
        self.limits = Limits()
        self.work: Path | None = None
        self.toolchain_bin = ""
        self.records: list[dict] = []
        self.backend_override = backend
        self._candidate_export_file: Path | None = None
        self._exports: dict[str, export_mod.Export] = {}
        self._protected_facts: list[dict] | None = None
        self._candidate_facts: list[dict] | None = None
        # declarations of the candidate carrying an init attribute (None: the scan did not run, so no driver may
        # import the candidate either)
        self._initializers: list[dict] | None = []

    # ---- helpers -----------------------------------------------------------------
    def _log(self, name: str, rec: ProcessRecord) -> None:
        self.records.append({"step": name, **rec.to_json()})
        if rec.isolation != "none":
            self.evidence.isolation = rec.isolation
        (self.run_dir / f"{len(self.records):02d}-{name}.log").write_text(
            "$ " + " ".join(rec.command) + f"\n# exit={rec.exit_code} reason={rec.reason} seconds={rec.seconds}"
            f" cpu={rec.cpu_seconds} attempts={rec.attempts} timeout_kind={rec.timeout_kind}\n--- stdout\n"
            + rec.stdout + "\n--- stderr\n" + rec.stderr, encoding="utf-8")

    def _spec(self, extra_ro: list[str] = (), extra_rwx: list[str] = (), env: dict | None = None) -> SandboxSpec:
        tools = sorted({str(Path(e["path"]).parent) for e in self.manifest.binaries.values()
                        if e.get("path") and e.get("kind") == "standalone"})
        # the scrubbed environment would send `IO.FS.createTempFile` to the system default (`/tmp`), which the sandbox
        # does not let a child write; `bv_decide` creates its LRAT file there before it even normalises the goal
        # (red team r22). The private temp directory lives inside the already-writable `.lake`, so nothing new opens.
        tmp = str(self.work / ".lake" / "tmp")
        base_env = {"PATH": f"{self.toolchain_bin}{os.pathsep}/usr/bin:/bin", "HOME": self.env.get("HOME", "/"),
                    "LEAN_ABORT_ON_PANIC": "1", "TMPDIR": tmp, "TMP": tmp, "TEMP": tmp}
        if env:
            base_env.update(env)
        # pinned dependency trees are linked into the workspace; their digest was verified by the manifest, and they
        # stay read-only: a build that wanted to rewrite a pinned tree would be a build of something else
        deps = sorted({d[k] for d in self.manifest.dependencies for k in ("package_dir", "olean_root") if d.get(k)})
        return SandboxSpec(readable=[str(self.work), *deps, *extra_ro], writable=[str(self.work / ".lake"), *extra_rwx],
                           executable=[self.manifest.toolchain_root, *tools, "/usr/bin"], env=base_env,
                           mechanism=self.profile.doc["sandbox"]["mechanism"])

    def _result(self, checker: str, target: str, state: str, rec: ProcessRecord | None, binary: str = "",
                diagnostic: str = "", input_digest: str = "", facts: dict | None = None) -> BackendResult:
        res = BackendResult(checker=checker, target=target, state=state,
                            command=rec.command if rec else [], stdout=truncate(rec.stdout) if rec else "",
                            stderr=truncate(rec.stderr) if rec else "", exit_code=rec.exit_code if rec else None,
                            duration_seconds=rec.seconds if rec else 0.0, binary_path=binary,
                            binary_digest=digest_file(Path(binary)) if binary and Path(binary).is_file() else "",
                            profile_id=self.profile.id, profile_digest=self.profile.digest, input_digest=input_digest,
                            resources={"max_rss_kb": rec.max_rss_kb, "sandboxed": rec.sandboxed, "cpu_seconds": rec.cpu_seconds,
                                       "isolation": rec.isolation} if rec else {},
                            diagnostic=diagnostic or (rec.reason or "") if rec else diagnostic, facts=facts or {})
        self.evidence.record(res)
        return res

    def _all_targets(self, checker: str, state: str, rec: ProcessRecord | None, binary: str = "", diagnostic: str = "",
                     input_digest: str = "", facts: dict | None = None) -> None:
        for t in self.profile.target_names:
            self._result(checker, t, state, rec, binary, diagnostic, input_digest, facts)

    def _inconclusive(self, reason: str) -> None:
        self.evidence.environment_problems.append(reason)

    def _axiom_permitted(self, target: str, axiom: str) -> tuple[bool, dict | None]:
        if axiom in self.profile.doc["permitted_axioms"]:
            return True, None
        for entry in self.profile.doc.get("permitted_axiom_patterns", []):
            if pattern_matches(target, entry["pattern"], axiom):
                return True, entry
        return False, None

    # ---- pipeline ----------------------------------------------------------------
    def execute(self) -> dict:
        ev_bootstrap = Evidence(profile_id="", profile_digest="")
        self.evidence = ev_bootstrap
        try:
            self.profile = profile_mod.load(self.profile_path)
            profile_mod.verify_against_index(self.profile, self.protected_root / "index.json")
        except profile_mod.ProfileError as error:
            self._inconclusive(f"profile: {error}")
            return self._finish()
        prof = self.profile
        self.evidence = Evidence(profile_id=prof.id, profile_digest=prof.digest)
        self.evidence.environment_problems = ev_bootstrap.environment_problems
        lim = prof.doc["limits"]
        self.limits = Limits(wall_seconds=lim["wall_seconds"], memory_mb=lim["memory_mb"], output_bytes=lim["output_bytes"])

        # 2. manifest
        self.manifest = manifest_mod.build(prof, self.env)
        self.evidence.invocation["manifest"] = self.manifest.to_json()
        self.evidence.toolchain_matches = not any(p.startswith(("toolchain:", "stale-toolchain", "hash-mismatch", "missing-binary",
                                                                 "unpinned-binary", "capability-drift", "dependency-"))
                                                  for p in self.manifest.problems)
        self.evidence.sandbox_ok = not any(p.startswith("sandbox-unavailable") for p in self.manifest.problems)
        self.evidence.dependencies = list(self.manifest.dependencies)
        if not self.manifest.ok:
            for p in self.manifest.problems:
                self._inconclusive(p)
            return self._finish()
        self.toolchain_bin = str(Path(self.manifest.toolchain_root, "bin"))

        # 3./4. snapshots
        spec_dir = self.protected_root / "specs" / prof.doc["protected"].get("spec", "pilot")
        try:
            protected = workspace.snapshot_protected(spec_dir)
        except (ValueError, OSError) as error:
            self._inconclusive(f"protected spec: {error}")
            return self._finish()
        self.evidence.protected_digest = protected.digest
        self.evidence.protected_digest_matches = protected.digest == prof.doc["protected"]["digest"]
        if not self.evidence.protected_digest_matches:
            self._inconclusive(f"protected spec digest {protected.digest[:12]} != profile {prof.doc['protected']['digest'][:12]}")
            return self._finish()
        try:
            candidate = workspace.inspect_candidate(self.candidate_dir, prof.doc["candidate"]["modules"],
                                                   prof.toolchain["name"], lim,
                                                   protected_modules=prof.doc["protected"]["modules"])
        except (ValueError, OSError) as error:
            self._inconclusive(f"candidate: {error}")
            return self._finish()
        self.evidence.candidate_source_digest = candidate.digest
        self.evidence.candidate_pins_match = candidate.pins_match
        self.evidence.invocation["candidate"] = {"refused": candidate.refused, "ignored": candidate.ignored,
                                                 "pin_notes": candidate.pin_notes, "files": sorted(candidate.files)}
        if candidate.refused:
            self._inconclusive("candidate ships refused files (build artifacts, or a file under a protected module's "
                               f"name): {candidate.refused[:5]}")
            return self._finish()
        if not candidate.pins_match:
            self._inconclusive("candidate-pin-mismatch: " + "; ".join(candidate.pin_notes))
            return self._finish()

        # 5. workspace + builds
        self.work = self.run_dir / "work"
        closure = workspace.assemble(self.work, protected, candidate, prof.doc["protected"]["modules"],
                                     dependencies=self.manifest.dependencies)
        (self.work / ".lake" / "tmp").mkdir(parents=True, exist_ok=True)
        self.evidence.import_closure_digest = digest_json(closure)
        self.evidence.invocation["import_closure"] = closure
        protected_modules = prof.doc["protected"]["modules"]
        candidate_modules = prof.doc["candidate"]["modules"]
        lake = str(Path(self.toolchain_bin, "lake"))
        lib = self.work / ".lake" / "build" / "lib" / "lean"
        rec = None
        for module in protected_modules:
            rec = run([lake, "build", module], self.work, self.limits, self._spec())
            self._log(f"build-protected-{module}", rec)
            if rec.exit_code != 0 or rec.reason:
                self._inconclusive(f"protected module {module} failed to build: {rec.reason or rec.exit_code}")
                return self._finish()
        # The candidate build runs arbitrary code with write access to `.lake` (a build needs it), so it could
        # overwrite the protected module's build output. The protected outputs are therefore digested and the
        # protected module exported *before* any candidate code runs, and the outputs are re-verified afterwards
        # (red team r14): tampering is detected, and the export it could have targeted already exists.
        for module in protected_modules:
            olean = lib / (module.replace(".", "/") + ".olean")
            if olean.is_file():
                self.evidence.olean_digests[module] = digest_file(olean)
        exporter_name = prof.doc["exporter"]["executable"]
        exporter = self.manifest.path(exporter_name)
        lean_path = os.pathsep.join([str(lib), *[d["olean_root"] for d in self.manifest.dependencies if d.get("olean_root")],
                                     str(Path(self.manifest.toolchain_root, "lib", "lean"))])
        names = list(prof.target_names)
        self._export_module(protected_modules[0], exporter_name, exporter, names, lean_path)
        build_state = "accepted"
        for module in candidate_modules:
            rec = run([lake, "build", module], self.work, self.limits, self._spec())
            self._log(f"build-candidate-{module}", rec)
            state = outcome.map_exit("lean-build", rec.exit_code, rec.reason, prof.exit_table("lean-build"))
            if state != "accepted":
                build_state = state
                self._all_targets("lean-build", state, rec, lake, diagnostic=f"lake build {module}: {rec.reason or rec.exit_code}")
                break
        if build_state == "accepted":
            self._all_targets("lean-build", "accepted", rec, lake)
        for module in candidate_modules:
            olean = lib / (module.replace(".", "/") + ".olean")
            if olean.is_file():
                self.evidence.olean_digests[module] = digest_file(olean)
        if build_state != "accepted":
            return self._finish()
        tampered = []
        for module in protected_modules:
            olean = lib / (module.replace(".", "/") + ".olean")
            if not olean.is_file() or digest_file(olean) != self.evidence.olean_digests.get(module):
                tampered.append(module)
        if tampered:
            self._inconclusive(f"protected build outputs modified during the candidate build: {tampered}")
            return self._finish()

        # 6. the candidate export (the protected one was taken before the candidate build)
        self._export_module(candidate_modules[0], exporter_name, exporter, names, lean_path)
        self._candidate_export_file = self.run_dir / f"{candidate_modules[0]}.export.ndjson"
        cand_export = self._exports[candidate_modules[0]]
        prot_export = self._exports[protected_modules[0]]
        self.evidence.export_well_formed = cand_export.well_formed and prot_export.well_formed
        self.evidence.export_format_version = cand_export.format_version
        if not cand_export.well_formed:
            self._inconclusive("candidate export malformed: " + "; ".join(cand_export.errors[:3]))
        if not prot_export.well_formed:
            self._inconclusive("protected export malformed: " + "; ".join(prot_export.errors[:3]))
        for t in prof.targets:
            decl = cand_export.decls.get(t["name"])
            present = decl is not None and ((t["kind"] == "theorem" and decl.kind == "thm") or (t["kind"] == "definition" and decl.kind in ("def", "opaque")))
            if present:
                self.evidence.targets_present.append(t["name"])
            self._result("target-exists", t["name"], "accepted" if present else ("rejected" if cand_export.well_formed else "not-run"), None,
                         diagnostic="" if present else (f"{t['name']} not a {t['kind']} in the export" if cand_export.well_formed else "export unusable"))

        # adapter facts for both modules (module attribution, type_deps, execution boundaries)
        closure_names = sorted(set().union(*(cand_export.closure([t]) for t in prof.target_names)) | set(prof.target_names)) \
            if cand_export.well_formed else list(prof.target_names)
        # 6b. initializer scan (red team r18). A candidate `initialize` block runs inside every later process that
        # imports the module through the elaborator — the adapter and vacuity drivers, whose output the Gate records
        # as evidence. The scan imports the candidate *without* loading environment extensions, so no initializer
        # runs, and lists every declaration carrying an init attribute. When there is one (or the scan could not
        # run), no driver imports the candidate: the export alone carries the logical ledger and the ledger audit
        # marks the boundary.
        self._initializers = self._run_init_scan(candidate_modules)
        if self._initializers:
            self.evidence.invocation["initializers"] = self._initializers
        if self._initializers == []:
            self._candidate_facts = self._run_adapter(candidate_modules, closure_names, "adapter-candidate")
        self._protected_facts = self._run_adapter(protected_modules, list(prof.target_names), "adapter-protected")

        # 7./8. run the configured checkers through the selected backend
        from .backends.base import select as select_backend
        backend = select_backend(self, self.backend_override)
        self.evidence.invocation["backend"] = backend.name
        ok, why = backend.available(self)
        if not ok and self.backend_override:
            self._inconclusive(f"requested backend {backend.name} unavailable: {why}")
        backend.run_checkers(self)

        # 9. ledgers
        self._audit_ledgers(cand_export, candidate_modules)

        # 10. obligations
        self._obligations()
        return self._finish()

    def _export_module(self, module: str, exporter_name: str, exporter: str, names: list[str], lean_path: str) -> None:
        """Export one built module with the pinned exporter; parse it; record digest and exporter state."""
        prof = self.profile
        rec = run([exporter, module, "--", *names], self.work, self.limits,
                  self._spec(env={"LEAN_PATH": lean_path, "LEAN_SYSROOT": self.manifest.toolchain_root}))
        self._log(f"export-{module}", rec)
        path = self.run_dir / f"{module}.export.ndjson"
        path.write_text(rec.stdout, encoding="utf-8")
        self.evidence.export_digests[module] = digest_bytes(rec.stdout.encode("utf-8"))
        state = outcome.map_exit(exporter_name, rec.exit_code, rec.reason, prof.exit_table(exporter_name) or {"0": "accepted"})
        parsed = export_mod.parse(rec.stdout, prof.doc["exporter"]["format_version"]) if state == "accepted" else export_mod.Export()
        if state != "accepted":
            parsed.errors.append(f"exporter {state}: {rec.reason or rec.exit_code}")
        self._exports[module] = parsed
        self._result("exporter", module, state, rec, exporter, diagnostic="; ".join(parsed.errors[:3]),
                     input_digest=self.evidence.olean_digests.get(module, ""))

    # ---- in-house statement checks (Tier 2 #14-#16) ------------------------------------
    def _run_statement_checks(self) -> None:
        prof = self.profile
        prot_name = prof.doc["protected"]["modules"][0]
        cand_name = prof.doc["candidate"]["modules"][0]
        prot, cand = self._exports.get(prot_name), self._exports.get(cand_name)
        if prot is None or cand is None or not prot.well_formed or not cand.well_formed:
            for c in ("statement-match", "definition-hole", "protected-audit"):
                if prof.checker(c) is not None:
                    self._all_targets(c, "not-run", None, diagnostic="exports unusable")
            return
        holes = {t["name"]: bool(t.get("hole", False)) for t in prof.targets if t["kind"] == "definition"}
        prot_facts = {f["name"]: f for f in (self._protected_facts or [])}
        strict = bool(prof.doc["protected"].get("strict_closure", False))
        prot_module_sorry = sorted(n for n, f in prot_facts.items()
                                   if "sorryAx" in f.get("axioms", []) and n not in prof.target_names
                                   and f.get("module") in prof.doc["protected"]["modules"])
        for t in prof.targets:
            name = t["name"]
            if prof.checker("statement-match") is not None:
                if t["kind"] == "definition":
                    ok, why = export_mod.compare_definition(prot, cand, name, holes.get(name, False))
                else:
                    ok, why = export_mod.compare_statement(prot, cand, name, t["kind"])
                self._result("statement-match", name, "accepted" if ok else "rejected", None, diagnostic=why,
                             input_digest=self.evidence.export_digests.get(cand_name, ""),
                             facts={"protected_type_hash": prot.type_hash(name), "candidate_type_hash": cand.type_hash(name)})
            if prof.checker("definition-hole") is not None:
                deps = sorted(set((prot_facts.get(name) or {}).get("type_deps", [])) | set(holes)) if prot_facts else sorted(holes)
                deps = [d for d in deps if d != name and d in prot.decls]
                rows = []
                for d in deps:
                    kind = prot.decls[d].kind
                    if kind in ("def", "opaque"):
                        ok, why = export_mod.compare_definition(prot, cand, d, holes.get(d, False))
                    elif kind == "thm":
                        ok, why = export_mod.compare_statement(prot, cand, d, "theorem")
                    else:
                        # an inductive type, a constructor, a recursor, a quotient primitive or an axiom the
                        # statement depends on: restated identically, constructors included
                        ok, why = export_mod.compare_declaration(prot, cand, d)
                    rows.append({"name": d, "ok": ok, "detail": why, "hole": holes.get(d, False)})
                state = "accepted" if all(r["ok"] for r in rows) else "rejected"
                self._result("definition-hole", name, state, None,
                             diagnostic="; ".join(f"{r['name']}: {r['detail']}" for r in rows if not r["ok"])[:500]
                             or (f"{len(rows)} protected declaration(s) restated identically" if rows else "no local dependencies"),
                             facts={"declarations": rows})
            if prof.checker("protected-audit") is not None:
                type_axioms = prot.type_ledger(name) if name in prot.decls else []
                bad = [a for a in type_axioms if not self._axiom_permitted(name, a)[0]]
                present = name in prot.decls and prot.decls[name].kind in (("thm",) if t["kind"] == "theorem" else ("def", "opaque"))
                state = "rejected" if (bad or not present or (strict and prot_module_sorry)) else "accepted"
                diag = ("; ".join(filter(None, [f"{name} absent from the protected export" if not present else "",
                                                f"statement depends on non-permitted axioms {bad}" if bad else "",
                                                f"protected module carries sorry in {prot_module_sorry}" if (strict and prot_module_sorry) else ""]))
                        or "statement built on permitted axioms only")
                self._result("protected-audit", name, state, None, diagnostic=diag,
                             facts={"type_axioms": type_axioms, "protected_sorry_declarations": prot_module_sorry})

    # ---- external processes -----------------------------------------------------------
    def _run_leanchecker(self, candidate_modules: list[str]) -> None:
        prof = self.profile
        chk = prof.checker("leanchecker")
        if chk is None:
            return
        binary = str(Path(self.toolchain_bin, "leanchecker"))
        lake = str(Path(self.toolchain_bin, "lake"))
        worst = "accepted"
        last = None
        for module in candidate_modules:
            rec = run([lake, "env", binary, *chk.get("args", []), module], self.work, self.limits, self._spec())
            self._log(f"leanchecker-{module}", rec)
            state = outcome.map_exit("leanchecker", rec.exit_code, rec.reason, chk["exit_codes"])
            last = rec
            if state != "accepted":
                worst = state
                break
        self._all_targets("leanchecker", worst, last, binary, input_digest=self.evidence.olean_digests.get(candidate_modules[0], ""))

    def _run_con_leche(self, export_file: Path, export_digest: str) -> None:
        prof = self.profile
        chk = prof.checker("con-leche")
        binary = self.manifest.path("con-leche")
        if not binary:
            self._all_targets("con-leche", "not-run", None, diagnostic="con-leche not provisioned")
            return
        rec = run([binary, *chk.get("args", ["--verified"]), "--jobs=2", str(export_file)], self.run_dir, self.limits,
                  SandboxSpec(readable=[str(self.run_dir)], writable=[], executable=[str(Path(binary).parent)],
                              env={"PATH": "/usr/bin:/bin", "HOME": "/"}, mechanism=prof.doc["sandbox"]["mechanism"]))
        self._log("con-leche", rec)
        state = outcome.map_exit("con-leche", rec.exit_code, rec.reason, chk["exit_codes"])
        diag = (rec.stdout + rec.stderr).strip().splitlines()[-1][:300] if (rec.stdout + rec.stderr).strip() else ""
        self._all_targets("con-leche", state, rec, binary, diagnostic=diag, input_digest=export_digest)

    @staticmethod
    def _fill(value, subst: dict[str, str]):
        """Fill the kernel placeholders in a string, or in the strings of a list/dict (config files)."""
        if isinstance(value, str):
            for key, repl in subst.items():
                value = value.replace(key, repl)
            return value
        if isinstance(value, list):
            return [GateRun._fill(v, subst) for v in value]
        if isinstance(value, dict):
            return {k: GateRun._fill(v, subst) for k, v in value.items()}
        return value

    def _kernel_subst(self, chk: dict) -> dict[str, str]:
        """The placeholders an external kernel's pinned templates may use. A kernel driven by a configuration
        file (nanoda) declares ``config``: the Gate writes it, with the placeholders filled, next to the export
        and offers its path as ``{config}``."""
        cand = self.profile.doc["candidate"]["modules"][0]
        subst = {"{export}": str(self._candidate_export_file or ""), "{module}": cand,
                 "{lib}": str(self.work / ".lake" / "build" / "lib" / "lean") if self.work else "",
                 "{toolchain}": self.manifest.toolchain_root if self.manifest else "",
                 "{work}": str(self.work or "")}
        if isinstance(chk.get("config"), dict):
            path = self.run_dir / f"kernel-{chk['name']}.json"
            path.write_text(json.dumps(self._fill(chk["config"], subst), indent=1), encoding="utf-8")
            subst["{config}"] = str(path)
        return subst

    def kernel_args(self, chk: dict) -> list[str]:
        """Substitute the placeholders an external kernel's pinned argument template may use."""
        return self._fill(list(chk.get("args", ["{export}"])), self._kernel_subst(chk))

    def _run_external_kernels(self) -> None:
        """Independent kernels replay the candidate: from the export (nanoda, con-leche style) or from the
        workspace's .olean files (lean4lean, ``cwd: work`` with ``env.LEAN_PATH``). Each is its own row, and any
        rejection of a kernel-accepted candidate is a recorded disagreement (Tier 4 #22)."""
        prof = self.profile
        for chk in prof.doc["checkers"]:
            if chk.get("role") != "kernel":
                continue
            name = chk["name"]
            binary = self.manifest.path(name)
            if not binary:
                self._all_targets(name, "not-run", None, diagnostic=f"{name} not provisioned")
                continue
            subst = self._kernel_subst(chk)
            env = {"PATH": "/usr/bin:/bin", "HOME": "/", **self._fill(dict(chk.get("env", {})), subst)}
            cwd = self.work if chk.get("cwd") == "work" and self.work else self.run_dir
            rec = run([binary, *self._fill(list(chk.get("args", ["{export}"])), subst)], cwd, self.limits,
                      SandboxSpec(readable=[str(self.run_dir), str(self.work)], writable=[],
                                  executable=[str(Path(binary).parent), self.manifest.toolchain_root],
                                  env=env, mechanism=prof.doc["sandbox"]["mechanism"]))
            self._log(f"kernel-{name}", rec)
            state = outcome.map_exit(name, rec.exit_code, rec.reason, chk["exit_codes"])
            diag = (rec.stdout + rec.stderr).strip().splitlines()[-1][:300] if (rec.stdout + rec.stderr).strip() else ""
            self._all_targets(name, state, rec, binary, diagnostic=diag,
                              input_digest=self.evidence.export_digests.get(prof.doc["candidate"]["modules"][0], ""))

    def _install_adapter(self, module: str, source_file: Path, step: str) -> bool:
        """Compile a QED_LEAF adapter as its own module (it imports only `Lean`) into the workspace's library
        directory, sandboxed, before any driver imports candidate code: no notation, macro or elaborator the
        candidate declares can then change how QED_LEAF's reporting code is parsed or elaborated."""
        lib = self.work / ".lake" / "build" / "lib" / "lean"
        olean = lib / f"{module}.olean"
        if olean.is_file():
            return True
        lib.mkdir(parents=True, exist_ok=True)
        (self.work / f"{module}.lean").write_text(source_file.read_text(encoding="utf-8"), encoding="utf-8")
        lean = str(Path(self.toolchain_bin, "lean"))
        lake = str(Path(self.toolchain_bin, "lake"))
        rec = run([lake, "env", lean, "-M", str(self.limits.memory_mb), "-o", str(olean), f"{module}.lean"], self.work,
                  self.limits, self._spec())
        self._log(f"{step}-compile", rec)
        if rec.exit_code != 0 or rec.reason or not olean.is_file():
            self._inconclusive(f"{step}: adapter {module} failed to compile: {rec.reason or rec.exit_code}")
            return False
        return True

    def _lean_driver(self, driver: str, adapter: str, source_file: Path, keyword: str, modules: list[str], args: dict,
                     marker: str, step: str) -> list | dict | None:
        """Run a driver in the workspace under the sandbox and return the one ``marker=`` JSON line.

        The driver is only imports plus a bare keyword; the arguments go through ``qedleaf-args.json``, never
        through Lean syntax parsed under the candidate's notation."""
        if not self._install_adapter(adapter, source_file, step):
            return None
        (self.work / "qedleaf-args.json").write_text(json.dumps(args), encoding="utf-8")
        path = self.work / f"{driver}.lean"
        path.write_text("import Lean\nimport " + adapter + "\n" + "\n".join(f"import {m}" for m in modules) + "\n\n" + keyword + "\n",
                        encoding="utf-8")
        lean = str(Path(self.toolchain_bin, "lean"))
        lake = str(Path(self.toolchain_bin, "lake"))
        rec = run([lake, "env", lean, "-M", str(self.limits.memory_mb), "-T", "200000", path.name], self.work,
                  self.limits, self._spec())
        self._log(step, rec)
        if rec.exit_code != 0 or rec.reason:
            self._inconclusive(f"{step} failed: {rec.reason or rec.exit_code}")
            return None
        lines = [ln.removeprefix(marker + "=") for ln in rec.stdout.splitlines() if ln.startswith(marker + "=")]
        if len(lines) != 1:
            self._inconclusive(f"{step} produced no output")
            return None
        try:
            return json.loads(lines[0])
        except json.JSONDecodeError:
            self._inconclusive(f"{step} output is not JSON")
            return None

    def _run_adapter(self, modules: list[str], names: list[str], step: str = "adapter") -> list[dict] | None:
        facts = self._lean_driver("QEDLeafAudit" + ("Protected" if step.endswith("protected") else ""), "QEDLeafAdapterExtract",
                                  PACKAGE_ROOT / "Extract.lean", "qed_leaf_extract", modules,
                                  {"modules": list(modules), "names": list(names)}, "QED_LEAF_FACTS", step)
        if facts is None:
            return None
        (self.run_dir / f"{step}.facts.json").write_text(json.dumps(facts, indent=1), encoding="utf-8")
        return facts

    def _run_init_scan(self, modules: list[str]) -> list[dict] | None:
        """List the candidate's `[init]` declarations without executing any of them (the driver imports only the
        adapter; the adapter imports the candidate with `loadExts := false`). None when the scan did not run."""
        rows = self._lean_driver("QEDLeafInitScan", "QEDLeafAdapterInitScan", PACKAGE_ROOT / "InitScan.lean",
                                 "qed_leaf_initscan", [], {"modules": list(modules)}, "QED_LEAF_INIT", "init-scan")
        if not isinstance(rows, list):
            return None
        rows = [r for r in rows if isinstance(r, dict) and r.get("name")]
        (self.run_dir / "init-scan.json").write_text(json.dumps(rows, indent=1), encoding="utf-8")
        return rows

    def _run_vacuity_probe(self) -> None:
        prof = self.profile
        if self._initializers is None or self._initializers:
            self._all_targets("vacuity-probe", "not-run", None,
                              diagnostic="no driver imports a candidate that declares initializers (or whose initializer scan did not run)")
            return
        rows = self._lean_driver("QEDLeafVacuity", "QEDLeafAdapterVacuity", PACKAGE_ROOT / "Vacuity.lean", "qed_leaf_vacuity",
                                 prof.doc["candidate"]["modules"], {"targets": list(prof.target_names)},
                                 "QED_LEAF_VACUITY", "vacuity-probe")
        if not isinstance(rows, list):
            self._all_targets("vacuity-probe", "crash", None, diagnostic="probe did not run")
            return
        by_name = {r.get("name"): r for r in rows if isinstance(r, dict)}
        for t in prof.target_names:
            row = by_name.get(t)
            if row is None:
                self._result("vacuity-probe", t, "not-run", None, diagnostic="no probe row")
                continue
            contradictory = bool(row.get("contradictory"))
            self._result("vacuity-probe", t, "rejected" if contradictory else "accepted", None,
                         diagnostic="hypotheses prove False (vacuous statement)" if contradictory else "hypotheses consistent under bounded automation",
                         facts=row)

    def _audit_ledgers(self, exp: export_mod.Export, modules: list[str]) -> None:
        prof = self.profile
        permitted_ex = set(prof.doc["permitted_execution_boundaries"])
        facts = self._candidate_facts
        by_name = {f["name"]: f for f in facts} if facts is not None else {}
        for t in prof.target_names:
            entry = {"logical": [], "execution": []}
            logical_export = exp.logical_ledger(t) if (exp.well_formed and t in exp.decls) else None
            logical_lean = sorted(by_name[t]["axioms"]) if t in by_name else None
            if logical_export is None and logical_lean is None:
                self._result("ledger-audit", t, "not-run", None, diagnostic="no export and no adapter facts for the target")
                continue
            if logical_export is not None and logical_lean is not None and set(logical_export) != set(logical_lean):
                self.evidence.disagreement = True
                self.evidence.disagreements.append({"target": t, "kind": "ledger", "export": logical_export, "lean": logical_lean})
                self._result("ledger-audit", t, "crash", None, diagnostic=f"export-derived axioms {logical_export} != Lean collectAxioms {logical_lean}")
                continue
            entry["logical"] = logical_export if logical_export is not None else logical_lean
            execution = set(exp.execution_ledger(t)) if exp.well_formed and t in exp.decls else set()
            # an initializer is module-level: it runs for every consumer of the release, whichever target they use
            execution.update(f"initializer:{row['name']}" for row in (self._initializers or []))
            reach = exp.closure([t]) if exp.well_formed and t in exp.decls else {t}
            core = []
            for name in reach:
                f = by_name.get(name)
                if not f:
                    continue
                marks = []
                if f.get("implemented_by"):
                    marks.append(f"implemented_by:{name}->{f['implemented_by']}")
                if f.get("extern"):
                    marks.append(f"extern:{name}")
                if f.get("unsafe"):
                    marks.append(f"unsafe:{name}")
                if f.get("partial"):
                    marks.append(f"partial:{name}")
                if not marks:
                    continue
                if str(f.get("module", "")).split(".")[0] in CORE_MODULE_PREFIXES:
                    core.extend(marks)          # part of the pinned toolchain's trust; reported, not policed
                else:
                    execution.update(marks)
            entry["execution"] = sorted(execution)
            self.evidence.ledgers[t] = entry
            bad_ax = []
            for ax in entry["logical"]:
                ok, pattern = self._axiom_permitted(t, ax)
                if not ok:
                    bad_ax.append(ax)
                elif pattern is not None:
                    self.evidence.declared_trust.append({"target": t, "axiom": ax, "pattern": pattern["pattern"], "trust": pattern["trust"]})
            bad_ex = sorted(execution - permitted_ex)
            state = "rejected" if (bad_ax or bad_ex) else "accepted"
            self._result("ledger-audit", t, state, None,
                         diagnostic=("; ".join(filter(None, [f"non-permitted axioms {bad_ax}" if bad_ax else "",
                                                             f"non-permitted execution boundaries {bad_ex}" if bad_ex else ""]))),
                         facts={"core_execution_boundaries": sorted(set(core)), "closure_size": len(reach),
                                "initializers": [row["name"] for row in (self._initializers or [])],
                                "adapter_facts": facts is not None})

    def _obligations(self) -> None:
        prof = self.profile
        required = prof.required_checkers
        for t in prof.targets:
            for ob in t.get("obligations", []):
                if ob == "nonvacuous":
                    w = t["witness"]
                    ok = all(self.evidence.cell(c, w) == "accepted" for c in required)
                    detail = f"witness {w} accepted by all required checkers" if ok else f"witness {w} not accepted by every required checker"
                elif ob == "complexity":
                    b = t.get("bound_theorem", "")
                    ok = all(self.evidence.cell(c, b) == "accepted" for c in required)
                    detail = f"bound theorem {b} " + ("accepted" if ok else "not accepted")
                elif ob == "refinement":
                    r = t.get("relation_theorem", "")
                    ok = all(self.evidence.cell(c, r) == "accepted" for c in required)
                    detail = f"relation theorem {r} " + ("accepted" if ok else "not accepted")
                elif ob == "runtime":
                    entry = self.evidence.ledgers.get(t["name"])
                    ok = entry is not None and set(entry["execution"]) <= set(prof.doc["permitted_execution_boundaries"])
                    detail = "execution ledger within the approved boundary policy" if ok else "execution ledger not approved"
                else:
                    ok, detail = False, f"unknown obligation {ob}"
                self.evidence.obligations.append({"target": t["name"], "obligation": ob, "satisfied": bool(ok), "detail": detail})

    def _finish(self) -> dict:
        ev = self.evidence
        finished = datetime.now(timezone.utc)
        ev.invocation.update({"id": self.invocation, "started_on": self.started.isoformat(), "finished_on": finished.isoformat(),
                              "gate_version": __version__, "profile_path": str(self.profile_path), "run_dir": str(self.run_dir),
                              "process_records": self.records})
        ev.resources = {"wall_seconds": round((finished - self.started).total_seconds(), 3),
                        "steps": len(self.records), "max_rss_kb": max([r.get("max_rss_kb", 0) for r in self.records] or [0]),
                        "cpu_seconds": round(sum(r.get("cpu_seconds", 0) for r in self.records), 3),
                        "retried_steps": [r["step"] for r in self.records if r.get("attempts", 1) > 1]}
        ev_doc = ev.to_json()
        (self.run_dir / "evidence.json").write_text(json.dumps(ev_doc, indent=1, sort_keys=True), encoding="utf-8")
        pre = explain(self.profile.doc, ev_doc) if self.profile else {"outcome": "inconclusive", "reasons": ev.environment_problems}
        if self.profile and ev.environment_problems and pre["outcome"] == "passed":
            pre = {"outcome": "inconclusive", "reasons": list(ev.environment_problems)}
        decision = policy.decide(self.profile.doc if self.profile else None, ev_doc, self.env, self.run_dir) if self.profile else \
            {"outcome": "inconclusive", "reasons": pre["reasons"], "authority": "none", "binary_digest": ""}
        if pre["outcome"] == "passed" and decision["outcome"] != "passed":
            decision["reasons"] = list(decision.get("reasons", [])) + ["python pre-check disagreed with the Lean policy (pre-check was passed)"]
        from . import certificate as cert_mod
        if self.profile:
            statement = cert_mod.build_statement(self.profile.doc, ev_doc, decision, pre,
                                                 ev.invocation.get("manifest", {}), ev.invocation)
            signing_key = self.env.get("QEDLEAF_SIGNING_KEY")
            if signing_key and Path(signing_key).is_file():
                signing_key = Path(signing_key).read_text(encoding="utf-8").strip()
            emitted = cert_mod.emit(self.output_dir, statement, self.profile.doc, signing_key or None)
            cert_id = emitted["id"]
            effective = emitted["effective_outcome"]
            assurance = emitted["assurance"]
        else:
            certificate = {"schema": "qedleaf-certificate/2", "effective_outcome": "inconclusive",
                           "assurance": "unsigned-local", "statement": None, "envelope": None,
                           "limitations": list(ev.environment_problems), "reviewer_decision": None,
                           "created": finished.isoformat(), "decision": decision}
            cert_id = Store(self.output_dir).put("certificates", certificate)
            effective = "inconclusive"
            assurance = "unsigned-local"
        summary = {"status": effective, "certificate": cert_id, "assurance": assurance,
                   "path": str(self.output_dir / "certificates" / f"{cert_id}.json"), "run_dir": str(self.run_dir),
                   # the Gate's own refusal (artifact refused, tampering, build failure) comes first: the policy's
                   # reasons only restate the flags it derived from the evidence
                   "reasons": (list(ev.environment_problems)
                               + [r for r in decision.get("reasons", []) if r not in ev.environment_problems])[:8],
                   "authority": decision.get("authority"),
                   "isolation": ev.isolation}
        (self.run_dir / "summary.json").write_text(json.dumps(summary, indent=1), encoding="utf-8")
        if self.work and self.work.exists() and not self.env.get("QEDLEAF_KEEP_WORK"):
            shutil.rmtree(self.work, ignore_errors=True)
        return summary
