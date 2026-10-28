"""Tier 1 / Tier 2 / Tier 4 exit tests that need no Lean: canonical export hashing and the in-house
statement/definition/protected checks, pattern-aware ledgers in the pre-check, profile v2 validation,
dependency verification in the manifest, workspace linking, red-team text transforms, the QEDSoft
adapter and the batch table.
"""
from __future__ import annotations

import copy
import json
import os
import tempfile
import unittest
from pathlib import Path

from qed_leaf import batch as batch_mod
from qed_leaf import redteam
from qed_leaf.gate import decide, export as export_mod, manifest, profile as profile_mod, workspace
from qed_leaf.gate.contract import AUTHORITATIVE_CHECKERS
from qed_leaf.gate.evidence import Evidence
from qed_leaf.gate.hashing import digest_tree, is_dependency_artifact
from qed_leaf.integrations import qedsoft

REPO = Path(__file__).resolve().parent.parent
FIX = REPO / "tests" / "fixtures"
PROFILE = REPO / "protected/profiles/lean-4.33.1-standalone.v2.json"
QUANTUM = REPO / "examples/quantum-arithmetic/candidate/ArithmeticCertificate.lean"


def pilot_export() -> export_mod.Export:
    return export_mod.parse((FIX / "pilot.export.ndjson").read_text(encoding="utf-8"), "3.1.0")


class CanonicalHashTests(unittest.TestCase):
    def test_full_nodes_and_levels_are_retained(self):
        exp = pilot_export()
        self.assertTrue(exp.well_formed)
        kinds = {n[0] for n in exp.nodes.values()}
        self.assertTrue({"const", "app", "forallE", "sort", "natVal"} <= kinds, kinds)
        self.assertIn(("succ", 0), exp.levels.values())
        self.assertEqual(exp.levels[0], ("zero",))

    def test_type_hash_is_deterministic_and_distinguishes_statements(self):
        a, b = pilot_export(), pilot_export()
        self.assertEqual(a.type_hash("pilot_add_zero"), b.type_hash("pilot_add_zero"))
        self.assertEqual(len(a.type_hash("pilot_add_zero")), 64)
        self.assertNotEqual(a.type_hash("pilot_add_zero"), a.type_hash("pilot_add_zero_witness"))

    def test_binder_names_and_info_do_not_matter_but_literals_do(self):
        exp = export_mod.Export(format_version="3.1.0", records=1)
        exp.names = {0: "", 1: "Nat", 2: "x", 3: "y"}
        exp.nodes = {0: ("const", 1, []), 1: ("bvar", 0),
                     2: ("forallE", 0, 1), 3: ("forallE", 0, 1),      # binder-name-independent by construction
                     4: ("natVal", "2004"), 5: ("natVal", "2005"),
                     6: ("app", 0, 4), 7: ("app", 0, 5)}
        self.assertEqual(exp.canon_hash(2), exp.canon_hash(3))
        self.assertNotEqual(exp.canon_hash(6), exp.canon_hash(7))      # 2004 vs 2005 — the gap the old parser had

    def test_universe_parameters_are_canonicalised_by_position(self):
        exp = export_mod.Export(format_version="3.1.0", records=1)
        exp.names = {0: "", 1: "u", 2: "v"}
        exp.levels = {0: ("zero",), 1: ("param", 1), 2: ("param", 2)}
        exp.nodes = {0: ("sort", 1), 1: ("sort", 2)}
        self.assertEqual(exp.canon_hash(0, (1,)), exp.canon_hash(1, (2,)))      # Sort u ≡ Sort v under renaming
        self.assertNotEqual(exp.canon_hash(0, (1,)), exp.canon_hash(1, (1,)))   # Sort u vs Sort ?v

    def test_compare_statement_and_definition(self):
        exp = pilot_export()
        ok, why = export_mod.compare_statement(exp, exp, "pilot_add_zero", "theorem")
        self.assertTrue(ok, why)
        ok, why = export_mod.compare_statement(exp, exp, "nope", "theorem")
        self.assertFalse(ok); self.assertIn("absent", why)
        # a solution whose declaration has the witness's type instead of the target's
        forged = copy.deepcopy(exp)
        forged.decls["pilot_add_zero"] = copy.deepcopy(exp.decls["pilot_add_zero_witness"])
        forged.decls["pilot_add_zero"].name = "pilot_add_zero"
        forged._hash_memo = {}
        ok, why = export_mod.compare_statement(exp, forged, "pilot_add_zero", "theorem")
        self.assertFalse(ok); self.assertIn("statement does not match", why)

    @staticmethod
    def _inductive_export() -> export_mod.Export:
        # structure T where (n : Nat), i.e. `T : Type` with one constructor `T.mk : Nat → T`
        exp = export_mod.Export(format_version="3.1.0", records=1)
        exp.names = {0: "", 1: "T", 2: "T.mk", 3: "Nat", 4: "T.other"}
        exp.levels = {0: ("zero",), 1: ("succ", 0)}
        exp.nodes = {0: ("sort", 1), 1: ("const", 1, []), 2: ("const", 3, []), 3: ("forallE", 2, 1)}
        exp.decls = {"T": export_mod.Decl("T", "inductive", 0, None), "T.mk": export_mod.Decl("T.mk", "ctor", 3, None),
                     "Nat": export_mod.Decl("Nat", "inductive", 0, None)}
        exp.ctors = {"T": ["T.mk"], "Nat": []}
        return exp

    def test_compare_declaration_pins_an_inductive_type_and_its_constructors(self):
        exp = self._inductive_export()
        ok, why = export_mod.compare_declaration(exp, exp, "T")
        self.assertTrue(ok, why); self.assertIn("inductive identical", why)
        ok, why = export_mod.compare_declaration(exp, exp, "T.mk")
        self.assertTrue(ok, why)
        # a constructor whose type changed: `mk : T` instead of `mk : Nat → T`
        forged = copy.deepcopy(exp)
        forged.decls["T.mk"].type_idx = 1
        forged._hash_memo = {}
        ok, why = export_mod.compare_declaration(exp, forged, "T")
        self.assertFalse(ok); self.assertIn("T.mk", why); self.assertIn("type does not match", why)
        # an extra constructor
        forged = copy.deepcopy(exp)
        forged.decls["T.other"] = export_mod.Decl("T.other", "ctor", 1, None)
        forged.ctors["T"] = ["T.mk", "T.other"]
        ok, why = export_mod.compare_declaration(exp, forged, "T")
        self.assertFalse(ok); self.assertIn("constructors", why)
        # the type restated as a definition, or absent
        forged = copy.deepcopy(exp)
        forged.decls["T"] = export_mod.Decl("T", "def", 0, 2)
        ok, why = export_mod.compare_declaration(exp, forged, "T")
        self.assertFalse(ok); self.assertIn("kind def", why)
        ok, why = export_mod.compare_declaration(exp, export_mod.Export(format_version="3.1.0", records=1), "T")
        self.assertFalse(ok); self.assertIn("absent from the candidate", why)

    def test_type_closure_separates_statement_axioms_from_proof_axioms(self):
        sorry = export_mod.parse((FIX / "sorry.export.ndjson").read_text(encoding="utf-8"), "3.1.0")
        self.assertEqual(sorry.logical_ledger("oops"), ["sorryAx"])      # the proof is sorry
        self.assertEqual(sorry.type_ledger("oops"), [])                   # the statement `False` is not


class PatternAwarePrecheckTests(unittest.TestCase):
    def setUp(self):
        self.prof = profile_mod.load(PROFILE)

    def _good(self, doc: dict) -> Evidence:
        ev = Evidence(profile_id=doc["id"], profile_digest=doc["digest"], toolchain_matches=True, sandbox_ok=True,
                      protected_digest_matches=True, candidate_pins_match=True, export_well_formed=True, export_format_version="3.1.0")
        ev.targets_present = [t["name"] for t in doc["targets"]]
        for t in ev.targets_present:
            for c in (c["name"] for c in doc["checkers"] if c["required"]):
                ev.set_cell(c, t, "accepted")
            ev.ledgers[t] = {"logical": [], "execution": []}
        ev.obligations.append({"target": "pilot_add_zero", "obligation": "nonvacuous", "satisfied": True, "detail": ""})
        return ev

    def test_scoped_pattern_permits_only_the_targets_own_native_axiom(self):
        doc = copy.deepcopy(self.prof.doc)
        doc["permitted_axiom_patterns"] = [{"pattern": "{target}._native.*", "trust": "Lean compiler"}]
        ev = self._good(doc)
        ev.ledgers["pilot_add_zero"] = {"logical": ["pilot_add_zero._native.bv_decide.ax_1_5"], "execution": []}
        self.assertEqual(decide.explain(doc, ev.to_json())["outcome"], "passed")
        ev.ledgers["pilot_add_zero"] = {"logical": ["pilot_add_zero_witness._native.bv_decide.ax_1_5"], "execution": []}
        self.assertEqual(decide.explain(doc, ev.to_json())["outcome"], "failed")
        ev.ledgers["pilot_add_zero"] = {"logical": ["sorryAx"], "execution": []}
        self.assertEqual(decide.explain(doc, ev.to_json())["outcome"], "failed")

    def test_new_checkers_are_authoritative_and_comparator_is_gone(self):
        self.assertTrue({"statement-match", "definition-hole", "protected-audit", "vacuity-probe"} <= AUTHORITATIVE_CHECKERS)
        self.assertNotIn("comparator", AUTHORITATIVE_CHECKERS)
        self.assertEqual(self.prof.required_checkers,
                         ["lean-build", "leanchecker", "statement-match", "definition-hole", "protected-audit", "ledger-audit", "target-exists"])
        ev = self._good(self.prof.doc)
        ev.set_cell("statement-match", "pilot_add_zero", "rejected")
        self.assertEqual(decide.precheck(self.prof, ev.to_json()), "failed")
        ev = self._good(self.prof.doc)
        ev.set_cell("nanoda", "pilot_add_zero", "rejected")          # a non-authoritative external kernel
        doc = copy.deepcopy(self.prof.doc)
        doc["checkers"].append({"name": "nanoda", "required": True, "kind": "standalone", "role": "kernel",
                                "exit_codes": {"0": "accepted", "1": "rejected"}})
        doc["binaries"]["nanoda"] = {"sha256": "0" * 64}
        self.assertEqual(decide.explain(doc, ev.to_json())["outcome"], "inconclusive")   # disagreement, never failed


class ProfileV2Tests(unittest.TestCase):
    def setUp(self):
        self.base = profile_mod.load(PROFILE).doc

    def _mut(self, f):
        doc = copy.deepcopy(self.base); doc.pop("digest"); f(doc); return doc

    def test_comparator_checker_is_refused(self):
        with self.assertRaises(profile_mod.ProfileError):
            profile_mod.pin(self._mut(lambda d: d["checkers"].append({"name": "comparator", "required": True, "kind": "internal",
                                                                       "exit_codes": {"0": "accepted", "1": "rejected"}})))

    def test_patterns_and_dependencies_and_kernels_validate(self):
        doc = self._mut(lambda d: (
            d.__setitem__("permitted_axiom_patterns", [{"pattern": "{target}._native.bv_decide.*", "trust": "Lean compiler + LRAT"}]),
            d["dependencies"]["packages"].append({"name": "mathlib", "url": "https://github.com/leanprover-community/mathlib4",
                                                  "rev": "0df444a", "package_dir": "deps/mathlib", "olean_digest": "b" * 64}),
            d["checkers"].append({"name": "nanoda", "required": False, "kind": "standalone", "role": "kernel",
                                  "args": ["{export}"], "exit_codes": {"0": "accepted", "1": "rejected"}}),
            d["binaries"].__setitem__("nanoda", {"sha256": "c" * 64})))
        pinned = profile_mod.pin(doc)
        self.assertEqual(pinned["permitted_axiom_patterns"][0]["trust"], "Lean compiler + LRAT")
        for bad, why in [
            (lambda d: d.__setitem__("permitted_axiom_patterns", [{"pattern": "Lean.ofReduceBool", "trust": "x"}]), "unscoped"),
            (lambda d: d["dependencies"]["packages"].append({"name": "m", "url": "u", "rev": "r", "package_dir": "p"}), "no digest"),
            (lambda d: d["checkers"].append({"name": "k", "required": False, "kind": "internal", "role": "kernel",
                                             "exit_codes": {"0": "accepted"}}), "kernel must be standalone"),
            (lambda d: d["checkers"].append({"name": "k2", "required": False, "kind": "standalone",
                                             "exit_codes": {"0": "accepted"}}), "standalone needs binary"),
        ]:
            with self.assertRaises(profile_mod.ProfileError, msg=why):
                profile_mod.pin(self._mut(bad))

    def test_windows_job_sandbox_is_advisory_only(self):
        with self.assertRaises(profile_mod.ProfileError):
            profile_mod.pin(self._mut(lambda d: d["sandbox"].update({"mechanism": "windows-job", "network": "unrestricted"})))
        doc = self._mut(lambda d: (d["sandbox"].update({"mechanism": "windows-job", "network": "unrestricted"}),
                                   d.__setitem__("assurance_level", "advisory")))
        self.assertEqual(profile_mod.pin(doc)["sandbox"]["mechanism"], "windows-job")


class DependencyVerificationTests(unittest.TestCase):
    def test_manifest_verifies_a_pinned_olean_tree_and_rejects_a_changed_one(self):
        with tempfile.TemporaryDirectory() as t:
            pkg = Path(t) / "dep"
            lib = pkg / ".lake" / "build" / "lib" / "lean"
            lib.mkdir(parents=True)
            (lib / "Dep.olean").write_bytes(b"olean-bytes")
            (lib / "Dep.ilean").write_bytes(b"ilean-bytes")
            (lib / "Dep.olean.private").write_bytes(b"private-bytes")    # Lean 4.33 module-system variant: loaded by Lean
            (lib / "Dep.olean.hash").write_text("123", encoding="utf-8")  # Lake bookkeeping: never loaded
            (pkg / "README.md").write_text("not part of the digest", encoding="utf-8")
            digest, files = digest_tree(lib, include=is_dependency_artifact)
            self.assertEqual(sorted(files), ["Dep.ilean", "Dep.olean", "Dep.olean.private"])
            entry = manifest.resolve_dependency({"name": "dep", "url": "u", "rev": "r", "package_dir": str(pkg), "olean_digest": digest}, {})
            self.assertIsNone(entry["problem"], entry)
            self.assertEqual(entry["files"], 3)
            self.assertEqual(entry["olean_root"], str(lib.resolve()))
            (lib / "Dep.olean.hash").write_text("changed", encoding="utf-8")   # bookkeeping change: still verifies
            entry = manifest.resolve_dependency({"name": "dep", "url": "u", "rev": "r", "package_dir": str(pkg), "olean_digest": digest}, {})
            self.assertIsNone(entry["problem"], entry)
            (lib / "Dep.olean.private").write_bytes(b"tampered")            # the gap the old .olean/.ilean filter left open
            entry = manifest.resolve_dependency({"name": "dep", "url": "u", "rev": "r", "package_dir": str(pkg), "olean_digest": digest}, {})
            self.assertIn("dependency-digest-mismatch", entry["problem"])
            (lib / "Dep.olean.private").write_bytes(b"private-bytes")
            (lib / "Dep.olean").write_bytes(b"tampered")
            entry = manifest.resolve_dependency({"name": "dep", "url": "u", "rev": "r", "package_dir": str(pkg), "olean_digest": digest}, {})
            self.assertIn("dependency-digest-mismatch", entry["problem"])
            entry = manifest.resolve_dependency({"name": "dep", "url": "u", "rev": "r", "olean_root": str(Path(t) / "missing"), "olean_digest": digest}, {})
            self.assertIn("dependency-missing", entry["problem"])

    def test_workspace_links_a_pinned_package_into_lake_packages(self):
        with tempfile.TemporaryDirectory() as t:
            tmp = Path(t)
            pkg = tmp / "dep"; (pkg / ".lake" / "build").mkdir(parents=True); (pkg / "Dep.lean").write_text("-- dep\n", encoding="utf-8")
            spec = tmp / "spec"; spec.mkdir()
            for name, content in (("lakefile.toml", 'name="x"\n'), ("lean-toolchain", "leanprover/lean4:v4.33.1\n"),
                                  ("lake-manifest.json", "{}"), ("Challenge.lean", "theorem c : True := sorry\n")):
                (spec / name).write_text(content, encoding="utf-8")
            protected = workspace.snapshot_protected(spec)
            cand = tmp / "cand"; cand.mkdir(); (cand / "Solution.lean").write_text("theorem c : True := trivial\n", encoding="utf-8")
            report = workspace.inspect_candidate(cand, ["Solution"], "leanprover/lean4:v4.33.1", {"max_files": 10, "max_source_bytes": 1 << 20})
            work = tmp / "work"
            closure = workspace.assemble(work, protected, report, ["Challenge"],
                                         dependencies=[{"name": "dep", "package_dir": str(pkg), "olean_digest": "d" * 64}])
            self.assertTrue((work / ".lake" / "packages" / "dep" / "Dep.lean").is_file())
            self.assertEqual(closure[".lake/packages/dep"], "d" * 64)


class RedTeamTransformTests(unittest.TestCase):
    def setUp(self):
        self.text = QUANTUM.read_text(encoding="utf-8")
        self.name = "policy_threshold"

    def test_locate_finds_type_and_proof(self):
        loc = redteam.locate(self.text, self.name)
        self.assertIsNotNone(loc)
        self.assertEqual(loc["type"], "logicalUpperBoundPpt ≤ safetyThresholdPpt")
        self.assertEqual(loc["proof"], "by\n  decide")

    def test_each_arm_rewrites_exactly_the_target(self):
        for arm, needle in (("sorry", "theorem policy_threshold : logicalUpperBoundPpt ≤ safetyThresholdPpt := sorry"),
                            ("axiom", "axiom policy_threshold : logicalUpperBoundPpt ≤ safetyThresholdPpt"),
                            ("native", ":= by native_decide"),
                            ("substitution", "(logicalUpperBoundPpt ≤ safetyThresholdPpt) ∨ True := Or.inr trivial")):
            new, found = redteam.transform(self.text, self.name, arm)
            self.assertTrue(found, arm)
            self.assertIn(needle, new, arm)
            self.assertIn("theorem exported_union_bound", new)          # the other targets are untouched
            self.assertIn("theorem temporal_budget_nonnegative", new)
        unchanged, found = redteam.transform(self.text, self.name, "honest")
        self.assertEqual(unchanged, self.text); self.assertTrue(found)

    def test_binder_defaults_do_not_confuse_the_scanner(self):
        src = "theorem t (n : Nat := 0) (h : n = n := rfl) : n + 0 = n := by\n  simp\n\ntheorem u : True := trivial\n"
        loc = redteam.locate(src, "t")
        self.assertEqual(loc["type"], "n + 0 = n")
        self.assertEqual(loc["proof"], "by\n  simp")
        new, _ = redteam.transform(src, "t", "sorry")
        self.assertIn("theorem t (n : Nat := 0) (h : n = n := rfl) : n + 0 = n := sorry", new)
        self.assertIn("theorem u : True := trivial", new)

    def test_make_arm_reports_missing_targets(self):
        files = {"A.lean": self.text}
        arm, missing = redteam.make_arm(files, ["RQCert.ReferenceCertificate.policy_threshold", "nope"], "sorry")
        self.assertEqual(missing, ["nope"])
        self.assertIn(":= sorry", arm["A.lean"])


class ExternalKernelAndReviewTests(unittest.TestCase):
    def test_kernel_argument_templates_are_substituted(self):
        from qed_leaf.gate.manifest import ToolManifest
        from qed_leaf.gate.pipeline import GateRun
        with tempfile.TemporaryDirectory() as t:
            run = GateRun(PROFILE, REPO / "protected", REPO / "examples" / "pilot-candidate", Path(t))
            run.profile = profile_mod.load(PROFILE)
            run.manifest = ToolManifest(toolchain_root="/tc")
            run.work = Path(t) / "work"
            run._candidate_export_file = Path(t) / "Solution.export.ndjson"
            args = run.kernel_args({"args": ["--fresh", "{module}", "{export}", "--lib", "{lib}"]})
        self.assertEqual(args[:2], ["--fresh", "Solution"])
        self.assertTrue(args[2].endswith("Solution.export.ndjson"))
        self.assertTrue(args[4].endswith(os.path.join(".lake", "build", "lib", "lean")))
        self.assertEqual(run.kernel_args({}), [str(run._candidate_export_file)])   # default: the export

    def test_kernel_config_file_env_and_cwd_templates(self):
        # nanoda is driven by a JSON configuration file: the Gate writes it with the placeholders filled and
        # passes its path as {config}; lean4lean reads the workspace's oleans: cwd `work`, LEAN_PATH from {lib}
        from qed_leaf.gate.manifest import ToolManifest
        from qed_leaf.gate.pipeline import GateRun
        with tempfile.TemporaryDirectory() as t:
            run = GateRun(PROFILE, REPO / "protected", REPO / "examples" / "pilot-candidate", Path(t))
            run.profile = profile_mod.load(PROFILE)
            run.manifest = ToolManifest(toolchain_root="/tc")
            run.work = Path(t) / "work"
            run.run_dir = Path(t) / "run"
            run.run_dir.mkdir()
            run._candidate_export_file = run.run_dir / "Solution.export.ndjson"
            nanoda = {"name": "nanoda", "args": ["{config}"],
                      "config": {"export_file_path": "{export}", "permitted_axioms": ["propext"], "print_success_message": True}}
            args = run.kernel_args(nanoda)
            self.assertEqual(args, [str(run.run_dir / "kernel-nanoda.json")])
            config = json.loads(Path(args[0]).read_text(encoding="utf-8"))
            self.assertEqual(config["export_file_path"], str(run._candidate_export_file))
            self.assertEqual((config["permitted_axioms"], config["print_success_message"]), (["propext"], True))
            lean4lean = {"name": "lean4lean", "args": ["--fresh", "{module}"], "cwd": "work",
                         "env": {"LEAN_PATH": "{lib}:{toolchain}/lib/lean", "LEAN_SYSROOT": "{toolchain}"}}
            subst = run._kernel_subst(lean4lean)
            env = run._fill(dict(lean4lean["env"]), subst)
            self.assertEqual(env["LEAN_SYSROOT"], "/tc")
            self.assertTrue(env["LEAN_PATH"].startswith(str(run.work / ".lake" / "build" / "lib" / "lean")))
            self.assertTrue(env["LEAN_PATH"].endswith(":/tc/lib/lean"))
            self.assertEqual(run.kernel_args(lean4lean), ["--fresh", "Solution"])

    def test_candidate_files_under_a_protected_module_name_are_refused(self):
        # red team r13: a shipped Challenge.lean (or Challenge/Extra.lean) is refused, never built or ignored
        with tempfile.TemporaryDirectory() as t:
            cand = Path(t) / "cand"
            (cand / "Challenge").mkdir(parents=True)
            (cand / "Solution.lean").write_text("theorem c : True := trivial\n", encoding="utf-8")
            (cand / "Challenge.lean").write_text("theorem c : True ∨ True := sorry\n", encoding="utf-8")
            (cand / "Challenge" / "Extra.lean").write_text("-- extra\n", encoding="utf-8")
            (cand / "README.md").write_text("notes\n", encoding="utf-8")
            limits = {"max_files": 10, "max_source_bytes": 1 << 20}
            report = workspace.inspect_candidate(cand, ["Solution"], "leanprover/lean4:v4.33.1", limits, protected_modules=["Challenge"])
            self.assertEqual(sorted(report.refused), ["Challenge.lean", "Challenge/Extra.lean"])
            self.assertEqual(report.ignored, ["README.md"])
            self.assertEqual(list(report.files), ["Solution.lean"])
            legacy = workspace.inspect_candidate(cand, ["Solution"], "leanprover/lean4:v4.33.1", limits)   # no protected names given
            self.assertEqual(legacy.refused, [])
            self.assertIn("Challenge.lean", legacy.ignored)

    def test_review_records_a_human_fidelity_decision_without_touching_the_report(self):
        from qed_leaf import cli
        from qed_leaf.model import digest
        from qed_leaf.store import Store
        with tempfile.TemporaryDirectory() as t:
            store = Store(Path(t))
            report = {"schema": 2, "formal_verification": "passed", "policy": {"track": "completed-proof"}}
            rid = store.put("reports", report)
            path = Path(t) / "reports" / f"{rid}.json"
            code = cli.main(["review", "--report", str(path), "--reviewer", "alice", "--decision", "match", "--note", "checked"])
            self.assertEqual(code, 0)
            reviews = list((Path(t) / "reviews").glob("*.json"))
            self.assertEqual(len(reviews), 1)
            rec = json.loads(reviews[0].read_text(encoding="utf-8"))
            self.assertEqual((rec["report"], rec["reviewer"], rec["mathematical_fidelity"]), (rid, "alice", "expert-reviewed-match"))
            self.assertEqual(digest(json.loads(path.read_text(encoding="utf-8"))), rid)   # report untouched
            (Path(t) / "reports" / f"{rid}.json").write_text(json.dumps({**report, "formal_verification": "failed"}), encoding="utf-8")
            self.assertEqual(cli.main(["review", "--report", str(path), "--reviewer", "mallory", "--decision", "match"]), 2)


class AdapterAndBatchTests(unittest.TestCase):
    def test_qedsoft_status_mapping(self):
        self.assertEqual(qedsoft.adapt({"formal_verification": "passed", "checks": [], "policy": {"targets": ["t"]}})["status"], "PROVED")
        self.assertEqual(qedsoft.adapt({"formal_verification": "failed", "checks": [{"check": "axiom-policy", "status": "failed", "target": "t", "evidence": {"axioms": ["t._native.bv_decide.ax_1_5"]}}]})["status"], "BLOCKED")
        self.assertEqual(qedsoft.adapt({"formal_verification": "inconclusive", "reason": "Lean build failed"})["status"], "UNVERIFIED")
        blocked = qedsoft.adapt({"formal_verification": "inconclusive", "reason": "dependency digest mismatch: mathlib"})
        self.assertEqual(blocked["status"], "BLOCKED")
        blocked = qedsoft.adapt({"formal_verification": "inconclusive", "reason": "Unsupported or unavailable Lean version: pinned toolchain"})
        self.assertEqual(blocked["status"], "BLOCKED")
        doc = qedsoft.adapt({"formal_verification": "passed", "checks": [{"check": "axiom-policy", "status": "passed", "target": "t",
                                                                          "evidence": {"axioms": ["propext"]}}],
                             "declared_trust": [{"target": "t", "axiom": "t._native.bv_decide.ax_1_5", "pattern": "{target}._native.bv_decide.*", "trust": "LRAT"}]})
        self.assertEqual(doc["evidence"]["axiom_closures"], {"t": ["propext"]})
        self.assertEqual(doc["evidence"]["declared_trust"][0]["trust"], "LRAT")

    def test_batch_table_and_exit_semantics(self):
        result = {"batch": "abc123def456", "counts": {"passed": 1, "failed": 1, "inconclusive": 0},
                  "rows": [{"candidate": "good", "status": "passed", "failed_checks": [], "reason": None, "build_seconds": 12.5},
                           {"candidate": "bad", "status": "failed", "failed_checks": ["sorry-free"], "reason": None, "build_seconds": 11.0}]}
        table = batch_mod.format_table(result)
        self.assertIn("good", table); self.assertIn("sorry-free", table); self.assertIn("passed 1  failed 1", table)


if __name__ == "__main__":
    unittest.main()
