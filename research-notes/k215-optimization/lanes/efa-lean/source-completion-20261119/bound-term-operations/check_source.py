from __future__ import annotations
import hashlib
import itertools
import json
from pathlib import Path
import re
import time

start = time.perf_counter()
out = Path(__file__).resolve().parent
root = out.parents[3]
project = root / "lanes/champion-lean-build/project"
new_modules = {
    "Champion.EFA303.Proof.FoundationTermRenaming": out / "FoundationTermRenaming.lean",
    "Champion.EFA303.Proof.FoundationBoundTermSubstitution": out / "FoundationBoundTermSubstitution.lean",
}
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
manifest_path = root / "targets/champions-manifest.json"
assert sha(manifest_path) == "9cb6ce8dffcf673e0842b420b2fc26008c9722c945e9196e1cb5a2efeefc2bf7"
manifest = json.loads(manifest_path.read_text(encoding="utf-8-sig"))
efa_anchors = [a for a in manifest["anchors"] if a["id"].startswith("EFA303_")]
for a in efa_anchors:
    assert sha(root / a["path"]) == a["full_file_sha256"]
    assert a["state"] == "DRAFT_SORRY"
meaning = next(d for d in manifest["definitions"] if d["module"] == "Champion.EFA303.Meaning")
assert sha(root / meaning["path"]) == meaning["sha256"]
prior_helper = root / "lanes/efa-lean/source-completion-20261119/FoundationTermSubstitution.lean"
assert sha(prior_helper) == "b6a0acf6776b6d4959168ca91e3691e45d102f36e57059141fb3a6db583ddede"

banned_imports = {a["module"] for a in manifest["anchors"]}
banned_imports.update(a["provider_module"] for a in manifest["anchors"])
def code(path):
    s = path.read_text(encoding="utf-8-sig")
    s = re.sub(r"/-.*?-/", "", s, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", "", s)
todo = list(new_modules.values())
closure = {}
externals = set()
while todo:
    path = todo.pop()
    relative = str(path.relative_to(root)).replace("\\", "/")
    if relative in closure:
        continue
    text = code(path)
    assert re.match(r"\s*module\b", text)
    assert not re.search(r"\b(sorry|sorryAx|admit|unsafe|native_decide)\b|^\s*(?:public\s+|private\s+)?axiom\s|set_option\s+max", text, flags=re.MULTILINE)
    imports = re.findall(r"^(?:public )?import\s+(\S+)", text, flags=re.MULTILINE)
    assert not set(imports) & banned_imports
    closure[relative] = {"sha256": sha(path), "imports": imports}
    for name in imports:
        if name.startswith("Champion."):
            dep = new_modules.get(name, project / (name.replace(".", "/") + ".lean"))
            assert dep.is_file(), str(dep)
            todo.append(dep)
        else:
            externals.add(name)
new_code = "\n".join(code(p) for p in new_modules.values())
assert re.findall(r"^def\s+(\w+)", new_code, flags=re.MULTILINE) == ["renameTerm"]
assert "Function.Injective" not in new_code
assert "encodeTerm" not in new_code
assert not re.search(r"^\s*(?:structure|inductive|abbrev)\s", new_code, flags=re.MULTILINE)

# Finite terms use every symbol of the pinned signature. They are not restricted
# to the image of the named encoder.
ZERO = ("zero",)
def family(n):
    atoms = [ZERO, ("f", 0), ("f", 1), ("f", 2)] + [("b", i) for i in range(n)]
    return atoms + [("succ", a) for a in atoms] + [
        (op, a, atoms[(i + 1) % len(atoms)])
        for op in ("add", "mul", "pow") for i, a in enumerate(atoms)]
families = {n: family(n) for n in range(5)}
def visit(t, b, f):
    if t[0] == "b":
        return b(t[1])
    if t[0] == "f":
        return f(t[1])
    return (t[0], *(visit(a, b, f) for a in t[1:]))
def read(names, t):
    return visit(t, lambda i: ("v", names[i]), lambda x: ("v", x))
def subst(t, x, u):
    if t[0] == "v":
        return u if t[1] == x else t
    return (t[0], *(subst(a, x, u) for a in t[1:]))
def rename(t, rho):
    if t[0] == "v":
        return ("v", rho(t[1]))
    return (t[0], *(rename(a, rho) for a in t[1:]))
def free_vars(t):
    if t[0] == "f":
        return {t[1]}
    if t[0] == "b":
        return set()
    return set().union(*(free_vars(a) for a in t[1:]))
def bshift(t):
    return visit(t, lambda i: ("b", i + 1), lambda y: ("f", y))
def shift(t):
    return visit(t, lambda i: ("b", i), lambda y: ("f", y + 1))
def subst_last(n, u, t):
    return visit(t, lambda i: u if i == n else ("b", i), lambda y: ("f", y))
def q_subst_last(n, u, t):
    def old_bound(i):
        return u if i == n else ("b", i)
    return visit(t, lambda i: ("b", 0) if i == 0 else bshift(old_bound(i - 1)),
                 lambda y: bshift(("f", y)))
def free(n, t):
    return visit(t, lambda i: ("f", 0) if i == n else ("b", i), lambda y: ("f", y + 1))

checks = {"bound_maps": 0, "lifts": 0, "name_renaming": 0, "shift": 0,
          "free": 0, "last_substitution": 0, "quantifier_lift": 0}
name_vectors = [[], [0], [1], [0, 0], [0, 1], [1, 0]]
rhos = [lambda x: x, lambda x: x + 1, lambda x: 0, lambda x: x % 2]
for names in name_vectors:
    n = len(names)
    for t in families[n]:
        for label in [0, 1, 3]:
            assert read([label] + names, bshift(t)) == read(names, t)
            checks["lifts"] += 1
        for rho in rhos:
            assert read([rho(i) for i in names], visit(t, lambda i: ("b", i), lambda y: ("f", rho(y)))) == rename(read(names, t), rho)
            checks["name_renaming"] += 1
        assert read([i + 1 for i in names], shift(t)) == rename(read(names, t), lambda x: x + 1)
        checks["shift"] += 1
    for t in families[n + 1]:
        assert read(names, free(n, t)) == read(names + [0], shift(t))
        checks["free"] += 1
    for x in range(4):
        if x in names:
            continue
        for u, t in itertools.product(families[n], families[n + 1]):
            if x not in free_vars(t):
                assert read(names, subst_last(n, u, t)) == subst(read(names + [x], t), x, read(names, u))
                checks["last_substitution"] += 1
        # One fully general lifted context per x. Repeated retained labels remain allowed.
        label = (x + 1) % 4
        for u, t in itertools.product(families[n][:7], families[n + 2]):
            lhs = q_subst_last(n, u, t)
            assert lhs == subst_last(n + 1, bshift(u), t)
            if x not in free_vars(t):
                assert read([label] + names, lhs) == subst(read([label] + names + [x], t), x, read(names, u))
                checks["quantifier_lift"] += 1
for source_n, names, indices in [(2, [8], [0, 0]), (2, [5, 5], [1, 0]), (0, [], [])]:
    for t in families[source_n]:
        mapped = visit(t, lambda i: ("b", indices[i]), lambda y: ("f", y))
        assert read(names, mapped) == read([names[i] for i in indices], t)
        checks["bound_maps"] += 1

# Freshness is necessary in each distinct binder/support position.
assert read([7], subst_last(1, ZERO, ("b", 0))) != subst(read([7, 7], ("b", 0)), 7, read([7], ZERO))
assert read([], subst_last(0, ZERO, ("f", 7))) != subst(read([7], ("f", 7)), 7, read([], ZERO))
assert read([7], q_subst_last(0, ZERO, ("b", 0))) != subst(read([7, 7], ("b", 0)), 7, read([], ZERO))
# Mistaking the last removed index for the new innermost index changes the result.
assert subst_last(1, ZERO, ("b", 0)) != ZERO
# Replacement freshness is deliberately not required.
assert read([], subst_last(0, ("f", 7), ("b", 0))) == subst(read([7], ("b", 0)), 7, ("v", 7))

assert sum(checks.values()) < 50000
pin_paths = [
    "targets/champions-manifest.json", meaning["path"], *(a["path"] for a in efa_anchors),
    "lanes/efa-lean/Proof/FoundationTerms.lean",
    "lanes/efa-lean/source-completion-20261119/FoundationTermSubstitution.lean",
    "lanes/efa-lean/source-completion-20261119/source-proof-audit.txt",
    "lanes/pra-lean/source-completion-20261119/efa-independent-review/independent-review.txt",
    "lanes/efa-lean/efa-model-existence-api-discovery.txt",
    "review/efa1-alpha-substitution-source.txt",
    "review/efa303-conventional-chain-accepted.json",
    "lanes/bb196-lean-build/pa196/vendor/Foundation/Foundation/Syntax/Predicate/Rew.lean",
    "lanes/bb196-lean-build/pa196/vendor/Foundation/Foundation/Syntax/Predicate/Term.lean",
    "lanes/bb196-lean-build/pa196/vendor/Foundation/Foundation/Vorspiel/Matrix.lean",
    "lanes/bb196-lean-build/pa196/vendor/Foundation/Foundation/FirstOrder/Syntax/Classical/Rew.lean",
    "lanes/bb196-lean-build/pa196/vendor/Foundation/Foundation/FirstOrder/LK/Basic.lean",
]
pins = {p: sha(root / p) for p in pin_paths}
result = {
    "status": "SOURCE_CHECKS_PASS_PENDING_INDEPENDENT_REVIEW_AND_LEAN",
    "new_modules": {m: {"path": str(p.relative_to(root)).replace("\\", "/"), "sha256": sha(p)} for m, p in new_modules.items()},
    "only_new_definition": "EFA1.FoundationSyntax.renameTerm",
    "frozen_efa_bytes_and_prior_helper_unchanged": True,
    "checked_champion_import_closure": closure,
    "external_imports_not_recursively_certified": sorted(externals),
    "placeholder_or_draft_import_violations_in_checked_closure": 0,
    "finite_check_counts": checks,
    "finite_check_total": sum(checks.values()),
    "distinct_generated_foundation_terms": sum(len(v) for v in families.values()),
    "freshness_negative_controls": 3,
    "binder_orientation_negative_controls": 1,
    "replacement_can_contain_replaced_name": True,
    "kernel_compilation_or_axiom_observation": False,
    "remote_action_or_observation": False,
    "sealed_exports": [],
    "source_check_seconds": time.perf_counter() - start,
    "limit": "Finite syntax regressions and text/hash checks are not Lean elaboration, universal proof certification, formula reflection, or endpoint closure."
}
(out / "input-pins.json").write_text(json.dumps(pins, indent=2) + "\n", encoding="utf-8")
(out / "source-check.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
print(json.dumps({k: v for k, v in result.items() if k not in {"checked_champion_import_closure", "external_imports_not_recursively_certified", "new_modules"}}, indent=2))