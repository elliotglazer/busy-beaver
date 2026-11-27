from __future__ import annotations
import hashlib
import itertools
import json
from pathlib import Path
import re
import time

started = time.perf_counter()
root = Path(__file__).resolve().parents[3]
out = Path(__file__).resolve().parent
helper = out / "FoundationTermSubstitution.lean"
project = root / "lanes/champion-lean-build/project"
manifest_path = root / "targets/champions-manifest.json"
manifest = json.loads(manifest_path.read_text(encoding="utf-8-sig"))
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
expected_manifest = "9cb6ce8dffcf673e0842b420b2fc26008c9722c945e9196e1cb5a2efeefc2bf7"
assert sha(manifest_path) == expected_manifest
efa_anchors = [a for a in manifest["anchors"] if a["id"].startswith("EFA303_")]
assert len(efa_anchors) == 3
for a in efa_anchors:
    assert sha(root / a["path"]) == a["full_file_sha256"]
    assert a["state"] == "DRAFT_SORRY"
meaning = next(d for d in manifest["definitions"] if d["module"] == "Champion.EFA303.Meaning")
assert sha(root / meaning["path"]) == meaning["sha256"]
for path in [
    "Proof/FoundationTerms.lean", "Proof/NormalizationFreeVars.lean",
    "Proof/CaptureAvoidingInstantiation.lean"]:
    assert sha(root / "lanes/efa-lean" / path) == sha(project / "Champion/EFA303" / path)

forbidden_imports = {a["module"] for a in manifest["anchors"]}
forbidden_imports.update(a["provider_module"] for a in manifest["anchors"])
import_pattern = re.compile(r"^(?:public )?import\s+(\S+)", re.MULTILINE)
forbidden_pattern = re.compile(r"\b(?:sorry|sorryAx|admit)\b|^\s*(?:public\s+|private\s+)?axiom\s", re.MULTILINE)
def code_text(path):
    text = path.read_text(encoding="utf-8-sig")
    text = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", "", text)
pending = [helper]
seen = set()
closure = {}
external = set()
while pending:
    file = pending.pop()
    if file in seen:
        continue
    seen.add(file)
    code = code_text(file)
    assert not forbidden_pattern.search(code), str(file)
    assert re.match(r"\s*module\b", code), str(file)
    imports = import_pattern.findall(code)
    assert not (set(imports) & forbidden_imports), str(file)
    closure[str(file.relative_to(root)).replace("\\", "/")] = {
        "sha256": sha(file), "imports": imports}
    for name in imports:
        if name.startswith("Champion."):
            source = project / (name.replace(".", "/") + ".lean")
            assert source.is_file(), str(source)
            pending.append(source)
        else:
            external.add(name)
assert not re.search(r"^\s*(?:def|abbrev|structure|inductive)\s", code_text(helper), re.MULTILINE)
exports = re.findall(r"^theorem\s+(\w+)", code_text(helper), re.MULTILINE)
assert exports == [
    "readTerm_rewrite_subst", "readTerm_rewrite_subst_empty",
    "rewrite_encodeTerm_subst", "readTerm_rewrite_encodeTerm"]

# Finite regressions follow the literal six frozen term constructors.
# These check mathematical transcription, not Lean elaboration.
ZERO = ("zero",)
def named_subst(t, x, u):
    if t[0] == "zero":
        return t
    if t[0] == "var":
        return u if t[1] == x else t
    return (t[0], *(named_subst(a, x, u) for a in t[1:]))
def encode(stack, t):
    if t[0] == "var":
        return ("bvar", stack.index(t[1])) if t[1] in stack else ("fvar", t[1])
    return (t[0], *(encode(stack, a) for a in t[1:]))
def read(names, t):
    if t[0] == "bvar":
        return ("var", names[t[1]])
    if t[0] == "fvar":
        return ("var", t[1])
    return (t[0], *(read(names, a) for a in t[1:]))
def rewrite(t, x, u):
    if t[0] == "bvar":
        return t
    if t[0] == "fvar":
        return u if t[1] == x else t
    return (t[0], *(rewrite(a, x, u) for a in t[1:]))
def family(atoms):
    return atoms + [("succ", a) for a in atoms] + [
        (op, a, atoms[(i + 1) % len(atoms)])
        for op in ("add", "mul", "pow") for i, a in enumerate(atoms)]
named = family([ZERO, ("var", 0), ("var", 1), ("var", 2)])
stacks = [[], [0], [1], [2], [0, 0], [0, 1], [1, 0], [1, 0, 1]]
encoding_cases = readback_cases = 0
for stack in stacks:
    arbitrary = family([ZERO, ("fvar", 0), ("fvar", 1), ("fvar", 2)] +
                       [("bvar", i) for i in range(len(stack))])
    for x in range(4):
        if x in stack:
            continue
        for u, t in itertools.product(named, repeat=2):
            lhs = rewrite(encode(stack, t), x, encode(stack, u))
            rhs = encode(stack, named_subst(t, x, u))
            assert lhs == rhs
            assert read(stack, lhs) == named_subst(t, x, u)
            encoding_cases += 1
        for u, t in itertools.product(arbitrary, repeat=2):
            assert read(stack, rewrite(t, x, u)) == named_subst(read(stack, t), x, read(stack, u))
            readback_cases += 1

# Removing the freshness premise would make both proposed general laws false.
assert read([0], rewrite(("bvar", 0), 0, ZERO)) != named_subst(read([0], ("bvar", 0)), 0, read([0], ZERO))
assert rewrite(encode([0], ("var", 0)), 0, encode([0], ZERO)) != encode([0], named_subst(("var", 0), 0, ZERO))

pin_paths = [
    "targets/champions-manifest.json",
    meaning["path"],
    *(a["path"] for a in efa_anchors),
    "lanes/efa-lean/source-dependencies.json",
    "review/efa303-conventional-chain-accepted.json",
    "lanes/efa-lean/calculus-efa1-refutation-equivalence-source-proof.txt",
    "lanes/efa-lean/efa-model-existence-api-discovery.txt",
    "review/efa1-alpha-substitution-source.txt",
    "lanes/efa-lean/efa1-alpha-substitution-independent-review.txt",
    "lanes/efa-lean/FoundationTerms-build-request.json",
    "lanes/efa-lean/Proof/FoundationTerms.lean",
    "lanes/efa-lean/Proof/NormalizationFreeVars.lean",
    "lanes/efa-lean/Proof/CaptureAvoidingInstantiation.lean",
    "lanes/champion-lean-build/next-lemmas65-results-retrieved.json",
    "lanes/champion-lean-build/next-lemmas68-import-feedback.json",
    "lanes/champion-lean-build/next-lemmas71-inputs.json",
    "review/checkpoint-20261119T031700Z-q-canonical-u-complete.json",
    "lanes/bb196-lean-build/pa196/vendor/Foundation/Foundation/Syntax/Predicate/Term.lean",
    "lanes/bb196-lean-build/pa196/vendor/Foundation/Foundation/Syntax/Predicate/Rew.lean",
]
pins = {p: sha(root / p) for p in pin_paths}
report = {
    "status": "SOURCE_CHECKS_PASS_NOT_COMPILED_NOT_INDEPENDENTLY_REVIEWED",
    "helper_sha256": sha(helper),
    "exports": ["EFA1.FoundationSyntax." + e for e in exports],
    "frozen_efa_bytes_match": True,
    "manifest_sha256": sha(manifest_path),
    "draft_anchor_count_scope_efa": len(efa_anchors),
    "draft_anchor_count_manifest": len(manifest["anchors"]),
    "unregistered_placeholders_in_checked_closure": 0,
    "draft_import_violations_in_checked_closure": 0,
    "checked_champion_dependency_closure": closure,
    "external_imports_not_recursively_scanned": sorted(external),
    "finite_encoding_and_readback_cases": encoding_cases,
    "finite_arbitrary_readback_cases": readback_cases,
    "freshness_negative_controls": 2,
    "compiled_this_run": False,
    "remote_observation_this_run": False,
    "sealed_this_run": 0,
    "local_check_seconds": time.perf_counter() - started,
    "scope_limit": "Text/hash/import checks and finite syntax regressions do not establish Lean elaboration, axiom closure, universal proof correctness or endpoint completion.",
}
(out / "input-pins.json").write_text(json.dumps(pins, indent=2) + "\n", encoding="utf-8")
(out / "source-check.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
print(json.dumps({k: v for k, v in report.items() if k not in {
    "checked_champion_dependency_closure", "external_imports_not_recursively_scanned", "exports"}}, indent=2))