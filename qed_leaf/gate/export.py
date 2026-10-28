"""Parse a lean4export NDJSON stream (format 3.1.0) and audit it.

This is the Gate's *independent* view of what was proved: it does not use
Lean's environment, only the export that the pinned exporter produced from
the ``.olean`` the Gate built. From it we derive:

* well-formedness (header present, format version as pinned, every record parses);
* which targets are present and of which kind;
* the transitive constant closure of each target (type and value) and hence
  the *logical trust ledger*: every ``axiom`` declaration reachable from it;
* the closure of the target's *type alone* (``type_closure``), which is what
  the protected-spec audit inspects: a ``sorry`` reachable from a statement
  means the statement is built on an unproved definition;
* ``unsafe``/``partial`` declarations reachable from it (execution ledger
  contributions; ``implemented_by``/``extern`` come from the Lean adapter
  because the export does not carry attributes);
* a canonical structural hash of every expression (``canon_hash``): binder
  names and binder info dropped, ``mdata`` transparent, universe parameters
  renamed by position. Two declarations state the same proposition exactly
  when the hashes of their types agree. This is the in-house replacement for
  Comparator's statement match (Tier 2 #13/#14).
"""
from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, field

FORMAT_KEY = "format"
DECL_KINDS = ("axiom", "thm", "def", "opaque", "quot", "inductive")
EXPR_KINDS = ("bvar", "fvar", "mvar", "sort", "const", "app", "lam", "forallE", "letE", "lit", "natVal", "strVal",
              "mdata", "proj")


@dataclass
class Decl:
    name: str
    kind: str
    type_idx: int | None
    value_idx: int | None
    unsafe: bool = False
    safety: str = "safe"
    extra_exprs: list[int] = field(default_factory=list)
    level_params: list[int] = field(default_factory=list)   # name indices, in declaration order


@dataclass
class Export:
    format_version: str = ""
    lean_version: str = ""
    lean_githash: str = ""
    exporter: str = ""
    names: dict[int, str] = field(default_factory=lambda: {0: ""})
    expr_consts: dict[int, list[int]] = field(default_factory=dict)   # expr idx -> const name idxs
    expr_children: dict[int, list[int]] = field(default_factory=dict) # expr idx -> child expr idxs
    nodes: dict[int, tuple] = field(default_factory=dict)             # expr idx -> (kind, *payload) full node
    levels: dict[int, tuple] = field(default_factory=lambda: {0: ("zero",)})  # level idx -> (kind, *payload)
    decls: dict[str, Decl] = field(default_factory=dict)
    ctors: dict[str, list[str]] = field(default_factory=dict)         # inductive name -> constructor names, in order
    errors: list[str] = field(default_factory=list)
    records: int = 0
    _hash_memo: dict = field(default_factory=dict, repr=False)

    @property
    def well_formed(self) -> bool:
        return not self.errors and bool(self.format_version) and self.records > 0

    # ---- closures ---------------------------------------------------------------------------
    def closure(self, roots: list[str]) -> set[str]:
        """Names of all declarations reachable from ``roots`` (inclusive) through types and values."""
        seen: set[str] = set()
        stack = [r for r in roots if r in self.decls]
        while stack:
            name = stack.pop()
            if name in seen:
                continue
            seen.add(name)
            decl = self.decls[name]
            for ref in self._consts_of_decl(decl):
                if ref in self.decls and ref not in seen:
                    stack.append(ref)
        return seen

    def type_closure(self, root: str) -> set[str]:
        """Declarations reachable from the *type* of ``root`` (then through their types and values)."""
        if root not in self.decls:
            return set()
        decl = self.decls[root]
        first = {self.names.get(n, f"?{n}") for n in self._consts_of_exprs([decl.type_idx] if decl.type_idx is not None else [])}
        return self.closure(sorted(first))

    def _consts_of_exprs(self, roots: list[int]) -> set[int]:
        out: set[int] = set()
        visited: set[int] = set()
        stack = list(roots)
        while stack:
            idx = stack.pop()
            if idx in visited:
                continue
            visited.add(idx)
            out.update(self.expr_consts.get(idx, ()))
            stack.extend(self.expr_children.get(idx, ()))
        return out

    def _consts_of_decl(self, decl: Decl) -> set[str]:
        roots = [e for e in (decl.type_idx, decl.value_idx, *decl.extra_exprs) if e is not None]
        return {self.names.get(n, f"?{n}") for n in self._consts_of_exprs(roots)}

    def logical_ledger(self, target: str) -> list[str]:
        return sorted(n for n in self.closure([target]) if self.decls[n].kind == "axiom")

    def type_ledger(self, target: str) -> list[str]:
        return sorted(n for n in self.type_closure(target) if self.decls[n].kind == "axiom")

    def execution_ledger(self, target: str) -> list[str]:
        out = []
        for n in self.closure([target]):
            d = self.decls[n]
            if d.unsafe or d.safety == "unsafe":
                out.append(f"unsafe:{n}")
            elif d.safety == "partial":
                out.append(f"partial:{n}")
            elif d.kind == "opaque" and f"{n}._unsafe_rec" in self.decls:
                # a `partial def`: the opaque constant a proof reaches is linked to its real (partial) code by
                # name convention only; the export shows the convention, not an attribute (red team r20)
                out.append(f"partial:{n}")
        return sorted(out)

    # ---- canonical hashing (statement identity) ---------------------------------------------
    def canon_level(self, idx: int, params: tuple[int, ...]) -> str:
        node = self.levels.get(idx, ("zero",))
        kind = node[0]
        if kind == "zero":
            return "0"
        if kind == "succ":
            return f"s({self.canon_level(node[1], params)})"
        if kind in ("max", "imax"):
            return f"{kind}({self.canon_level(node[1], params)},{self.canon_level(node[2], params)})"
        if kind == "param":
            return f"u{params.index(node[1])}" if node[1] in params else f"u?{self.names.get(node[1], node[1])}"
        return "?m"

    def canon_hash(self, idx: int | None, params: tuple[int, ...] = ()) -> str:
        """SHA-256 of the canonical structure of expression ``idx`` (hash-consed: linear in the DAG)."""
        if idx is None:
            return ""
        key = (idx, params)
        memo = self._hash_memo
        if key in memo:
            return memo[key]
        # iterative post-order over the DAG (no recursion limit; every child is hashed before its parents,
        # including children shared between several parents)
        stack: list[tuple[int, bool]] = [(idx, False)]
        while stack:
            i, expanded = stack.pop()
            if (i, params) in memo:
                continue
            if expanded:
                memo[(i, params)] = hashlib.sha256(self._canon_node(i, params).encode()).hexdigest()
                continue
            stack.append((i, True))
            for child in self._children_for_hash(i):
                if (child, params) not in memo:
                    stack.append((child, False))
        return memo[key]

    def _children_for_hash(self, idx: int) -> list[int]:
        node = self.nodes.get(idx)
        if node is None:
            return []
        kind = node[0]
        if kind == "app":
            return [node[1], node[2]]
        if kind in ("lam", "forallE"):
            return [node[1], node[2]]
        if kind == "letE":
            return [node[1], node[2], node[3]]
        if kind == "mdata":
            return [node[1]]
        if kind == "proj":
            return [node[3]]
        return []

    def _canon_node(self, idx: int, params: tuple[int, ...]) -> str:
        node = self.nodes.get(idx)
        if node is None:
            return f"?missing{idx}"
        kind = node[0]
        h = lambda child: self._hash_memo[(child, params)]
        if kind == "bvar":
            return f"#{node[1]}"
        if kind == "sort":
            return f"S({self.canon_level(node[1], params)})"
        if kind == "const":
            return f"C({self.names.get(node[1], node[1])}[{','.join(self.canon_level(u, params) for u in node[2])}])"
        if kind == "app":
            return f"A({h(node[1])},{h(node[2])})"
        if kind == "lam":
            return f"L({h(node[1])},{h(node[2])})"
        if kind == "forallE":
            return f"P({h(node[1])},{h(node[2])})"
        if kind == "letE":
            return f"E({h(node[1])},{h(node[2])},{h(node[3])})"
        if kind == "natVal":
            return f"N{node[1]}"
        if kind == "strVal":
            return "T" + json.dumps(node[1])
        if kind == "mdata":
            return h(node[1])
        if kind == "proj":
            return f"J({self.names.get(node[1], node[1])},{node[2]},{h(node[3])})"
        return f"?{kind}"

    def type_hash(self, name: str) -> str:
        d = self.decls.get(name)
        return self.canon_hash(d.type_idx, tuple(d.level_params)) if d else ""

    def value_hash(self, name: str) -> str:
        d = self.decls.get(name)
        return self.canon_hash(d.value_idx, tuple(d.level_params)) if d and d.value_idx is not None else ""


def _name_of(exp: Export, idx: int) -> str:
    return exp.names.get(idx, f"?{idx}")


def compare_statement(challenge: Export, solution: Export, name: str, kind: str) -> tuple[bool, str]:
    """Comparator's statement check, in-house: the solution's declaration ``name`` must have the
    same kind class, the same number of universe parameters and a structurally identical type."""
    c, s = challenge.decls.get(name), solution.decls.get(name)
    if c is None:
        return False, f"{name} absent from the protected export"
    if s is None:
        return False, f"{name} absent from the candidate export"
    if kind == "theorem" and s.kind != "thm":
        return False, f"{name} is a {s.kind} in the candidate, not a theorem"
    if kind == "definition" and s.kind not in ("def", "opaque"):
        return False, f"{name} is a {s.kind} in the candidate, not a definition"
    if kind == "definition" and c.kind != s.kind:
        return False, f"{name} kind {s.kind} in the candidate != {c.kind} in the protected spec"
    if len(c.level_params) != len(s.level_params):
        return False, f"{name} universe parameter count {len(s.level_params)} != {len(c.level_params)}"
    if c.safety != s.safety or bool(c.unsafe) != bool(s.unsafe):
        return False, f"{name} safety {s.safety}/{s.unsafe} != protected {c.safety}/{c.unsafe}"
    if challenge.type_hash(name) != solution.type_hash(name):
        return False, f"{name}: statement does not match the protected specification"
    return True, "statement matches"


def compare_definition(challenge: Export, solution: Export, name: str, hole: bool) -> tuple[bool, str]:
    """A protected definition must be *identical* in the candidate (type and value) unless it is a
    declared hole, in which case only kind/type/universes/safety must agree (Comparator's rule)."""
    ok, why = compare_statement(challenge, solution, name, "definition")
    if not ok:
        return ok, why
    if hole:
        return True, "definition hole: kind, type, universes and safety agree"
    if challenge.value_hash(name) != solution.value_hash(name):
        return False, f"{name}: definition body differs from the protected specification"
    return True, "definition identical to the protected specification"


def compare_declaration(challenge: Export, solution: Export, name: str) -> tuple[bool, str]:
    """A protected declaration that is neither a definition nor a theorem — an inductive type, a
    constructor, a recursor, a quotient primitive or an axiom — must be restated identically: the
    same kind, universe parameters, safety and type; a recursor also the same reduction rules; an
    inductive type also the same constructors, in order, each restated identically."""
    c, s = challenge.decls.get(name), solution.decls.get(name)
    if c is None:
        return False, f"{name} absent from the protected export"
    if s is None:
        return False, f"{name} absent from the candidate export"
    if c.kind != s.kind:
        return False, f"{name} kind {s.kind} in the candidate != {c.kind} in the protected spec"
    if len(c.level_params) != len(s.level_params):
        return False, f"{name} universe parameter count {len(s.level_params)} != {len(c.level_params)}"
    if c.safety != s.safety or bool(c.unsafe) != bool(s.unsafe):
        return False, f"{name} safety {s.safety}/{s.unsafe} != protected {c.safety}/{c.unsafe}"
    if challenge.type_hash(name) != solution.type_hash(name):
        return False, f"{name}: {c.kind} type does not match the protected specification"
    if c.kind == "rec":
        rules_c = [challenge.canon_hash(e, tuple(c.level_params)) for e in c.extra_exprs]
        rules_s = [solution.canon_hash(e, tuple(s.level_params)) for e in s.extra_exprs]
        if rules_c != rules_s:
            return False, f"{name}: recursor rules differ from the protected specification"
    if c.kind == "inductive":
        ctors_c, ctors_s = challenge.ctors.get(name, []), solution.ctors.get(name, [])
        if ctors_c != ctors_s:
            return False, f"{name}: constructors {ctors_s} != protected {ctors_c}"
        for ctor in ctors_c:
            ok, why = compare_declaration(challenge, solution, ctor)
            if not ok:
                return False, why
    return True, f"{c.kind} identical to the protected specification"


def parse(text: str, expected_format: str | None = None) -> Export:
    exp = Export()
    lines = text.splitlines()
    if not lines:
        exp.errors.append("empty export")
        return exp
    for lineno, line in enumerate(lines, 1):
        if not line.strip():
            continue
        try:
            rec = json.loads(line)
        except json.JSONDecodeError as error:
            exp.errors.append(f"line {lineno}: invalid JSON ({error.msg})")
            if len(exp.errors) > 20:
                break
            continue
        if not isinstance(rec, dict):
            exp.errors.append(f"line {lineno}: record is not an object")
            continue
        exp.records += 1
        if "meta" in rec:
            meta = rec["meta"]
            exp.format_version = str(meta.get(FORMAT_KEY, {}).get("version", ""))
            exp.lean_version = str(meta.get("lean", {}).get("version", ""))
            exp.lean_githash = str(meta.get("lean", {}).get("githash", ""))
            exp.exporter = str(meta.get("exporter", {}).get("name", ""))
            if lineno != 1:
                exp.errors.append(f"line {lineno}: meta header is not the first record")
            continue
        if "in" in rec:
            idx = rec["in"]
            if "str" in rec:
                pre = _name_of(exp, rec["str"]["pre"])
                exp.names[idx] = (pre + "." if pre else "") + rec["str"]["str"]
            elif "num" in rec:
                pre = _name_of(exp, rec["num"]["pre"])
                exp.names[idx] = (pre + "." if pre else "") + str(rec["num"]["i"])
            else:
                exp.errors.append(f"line {lineno}: unknown name record")
            continue
        if "il" in rec:
            idx = rec["il"]
            if "succ" in rec:
                exp.levels[idx] = ("succ", rec["succ"])
            elif "max" in rec:
                exp.levels[idx] = ("max", rec["max"][0], rec["max"][1])
            elif "imax" in rec:
                exp.levels[idx] = ("imax", rec["imax"][0], rec["imax"][1])
            elif "param" in rec:
                exp.levels[idx] = ("param", rec["param"])
            elif "zero" in rec:
                exp.levels[idx] = ("zero",)
            elif "mvar" in rec:
                exp.levels[idx] = ("mvar",)
            else:
                exp.errors.append(f"line {lineno}: unknown level record")
            continue
        if "ie" in rec:
            idx = rec["ie"]
            consts: list[int] = []
            children: list[int] = []
            kind = next((k for k in rec if k != "ie"), None)
            body = rec.get(kind)
            if kind == "const":
                consts.append(body["name"])
                exp.nodes[idx] = ("const", body["name"], list(body.get("us", [])))
            elif kind == "app":
                children += [body["fn"], body["arg"]]
                exp.nodes[idx] = ("app", body["fn"], body["arg"])
            elif kind in ("lam", "forallE"):
                children += [body["type"], body["body"]]
                exp.nodes[idx] = (kind, body["type"], body["body"])
            elif kind == "letE":
                children += [body["type"], body["value"], body["body"]]
                exp.nodes[idx] = ("letE", body["type"], body["value"], body["body"])
            elif kind == "proj":
                children.append(body["struct"])
                consts.append(body["typeName"])
                exp.nodes[idx] = ("proj", body["typeName"], body["idx"], body["struct"])
            elif kind == "mdata":
                inner = body["expr"] if isinstance(body, dict) else body
                children.append(inner)
                exp.nodes[idx] = ("mdata", inner)
            elif kind == "bvar":
                exp.nodes[idx] = ("bvar", body)
            elif kind == "sort":
                exp.nodes[idx] = ("sort", body)
            elif kind == "natVal":
                exp.nodes[idx] = ("natVal", str(body))
            elif kind == "strVal":
                exp.nodes[idx] = ("strVal", str(body))
            elif kind == "lit":
                if isinstance(body, dict) and "natVal" in body:
                    exp.nodes[idx] = ("natVal", str(body["natVal"]))
                elif isinstance(body, dict) and "strVal" in body:
                    exp.nodes[idx] = ("strVal", str(body["strVal"]))
                else:
                    exp.nodes[idx] = ("lit", json.dumps(body, sort_keys=True))
            elif kind in ("fvar", "mvar"):
                exp.nodes[idx] = (kind,)
            else:
                exp.errors.append(f"line {lineno}: unknown expression kind {kind}")
            exp.expr_consts[idx] = consts
            exp.expr_children[idx] = children
            continue
        kind = next((k for k in rec if k in DECL_KINDS), None)
        if kind is None:
            exp.errors.append(f"line {lineno}: unknown record {sorted(rec)[:3]}")
            continue
        body = rec[kind]
        if kind == "inductive":
            # v3.1.0 shape: {"inductive": {"ctors": [...], "recs": [...], "types": [...]}} or a flat record
            types = body.get("types") or ([body] if "name" in body else [])
            for t in types:
                name = _name_of(exp, t["name"])
                exp.decls[name] = Decl(name, "inductive", t.get("type"), None, unsafe=bool(t.get("isUnsafe")),
                                       extra_exprs=[], level_params=list(t.get("levelParams", [])))
                # the constructors of this type, in declaration order (a mutual block lists them per type)
                exp.ctors[name] = [_name_of(exp, c) for c in t.get("ctors", [])] or \
                    [_name_of(exp, c["name"]) for c in body.get("ctors", []) if c.get("induct") == t["name"]]
            for c in body.get("ctors", []):
                name = _name_of(exp, c["name"])
                exp.decls[name] = Decl(name, "ctor", c.get("type"), None, unsafe=bool(c.get("isUnsafe")),
                                       level_params=list(c.get("levelParams", [])))
            for r in body.get("recs", []):
                name = _name_of(exp, r["name"])
                extra = [rule["rhs"] for rule in r.get("rules", []) if "rhs" in rule]
                exp.decls[name] = Decl(name, "rec", r.get("type"), None, unsafe=bool(r.get("isUnsafe")), extra_exprs=extra,
                                       level_params=list(r.get("levelParams", [])))
            continue
        if kind == "quot":
            name = _name_of(exp, body["name"])
            exp.decls[name] = Decl(name, "quot", body.get("type"), None, level_params=list(body.get("levelParams", [])))
            continue
        name = _name_of(exp, body["name"])
        exp.decls[name] = Decl(name, kind, body.get("type"), body.get("value"), unsafe=bool(body.get("isUnsafe")),
                               safety=str(body.get("safety", "safe")), level_params=list(body.get("levelParams", [])))
    if not exp.format_version:
        exp.errors.append("missing meta header")
    if expected_format is not None and exp.format_version != expected_format:
        exp.errors.append(f"format version {exp.format_version!r} != pinned {expected_format!r}")
    return exp
