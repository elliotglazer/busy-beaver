from __future__ import annotations
import hashlib, json, re, time
from pathlib import Path

start = time.perf_counter()
out = Path(__file__).resolve().parent
root = out.parents[3]
project = root / "lanes/champion-lean-build/project"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
relative = lambda p: p.relative_to(root).as_posix()
manifest_path = root / "targets/champions-manifest.json"
assert sha(manifest_path) == "9cb6ce8dffcf673e0842b420b2fc26008c9722c945e9196e1cb5a2efeefc2bf7"
manifest = json.loads(manifest_path.read_text(encoding="utf-8-sig"))
pins = {relative(manifest_path): sha(manifest_path)}
for definition in manifest["definitions"]:
    path = root / definition["path"]
    assert sha(path) == definition["sha256"]
    pins[relative(path)] = sha(path)
for anchor in manifest["anchors"]:
    path = root / anchor["path"]
    assert anchor["state"] == "DRAFT_SORRY"
    assert sha(path) == anchor["full_file_sha256"]
    pins[relative(path)] = sha(path)

prior = out.parent
expected = {
    "lanes/efa-lean/Proof/FoundationTerms.lean": "42e49abe865c53fe91ff404444a75745d71e05592248e42181aa1632e9065690",
    "lanes/efa-lean/source-completion-20261119/FoundationTermSubstitution.lean": "b6a0acf6776b6d4959168ca91e3691e45d102f36e57059141fb3a6db583ddede",
    "lanes/efa-lean/source-completion-20261119/bound-term-operations/FoundationTermRenaming.lean": "f141f3d621226e6cb9a763fd429a1b1923cf947ec31e9bbdc3cad3c2f3497783",
    "lanes/efa-lean/source-completion-20261119/bound-term-operations/FoundationBoundTermSubstitution.lean": "defb3e41dc852749c819990d9e9310d4ad26f1c6d1931f340dcd1edba12bf6b1",
    "lanes/efa-lean/source-completion-20261119/bound-term-operations/input-pins.json": "37c4fee2dafa6cfaf5874fa9b98db6a04d7b1ce41882ca16b1f0aad7e842224c",
    "lanes/pra-lean/source-completion-20261119/efa-bound-independent-review/independent-review.txt": "682ab9585581d75ea535d461573a5858da0bb552995104bb2afc2ba3d04fb69c",
}
for rel, digest in expected.items():
    path = root / rel
    assert sha(path) == digest, rel
    pins[rel] = digest

prior_pins = json.loads((prior / "bound-term-operations/input-pins.json").read_text(encoding="utf-8-sig"))
for rel, digest in prior_pins.items():
    assert sha(root / rel) == digest, rel
    pins[rel] = digest
extra = [
    "lanes/bb196-lean-build/pa196/vendor/Foundation/Foundation/FirstOrder/Syntax/Classical/Formula.lean",
    "lanes/efa-lean/Proof/BoundNameNormalization.lean",
    "lanes/efa-lean/Proof/NormalizationFreeVars.lean",
    "lanes/efa-lean/Proof/CaptureAvoidingInstantiation.lean",
    "lanes/efa-lean/source-dependencies.json",
]
for rel in extra:
    pins[rel] = sha(root / rel)

files = ["FoundationFormulas", "FoundationFormulaSupport",
         "FoundationFormulaOperations", "FoundationFormulaCapture"]
overlay = {"Champion.EFA303.Proof." + name: out / (name + ".lean") for name in files}
overlay.update({
    "Champion.EFA303.Proof.FoundationTermSubstitution": prior / "FoundationTermSubstitution.lean",
    "Champion.EFA303.Proof.FoundationTermRenaming": prior / "bound-term-operations/FoundationTermRenaming.lean",
    "Champion.EFA303.Proof.FoundationBoundTermSubstitution": prior / "bound-term-operations/FoundationBoundTermSubstitution.lean",
})
banned = {a["module"] for a in manifest["anchors"]} | {a["provider_module"] for a in manifest["anchors"]}
def code(path):
    s = path.read_text(encoding="utf-8-sig")
    s = re.sub(r"/-.*?-/", "", s, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", "", s)
todo = [out / (name + ".lean") for name in files]
closure, external = {}, set()
while todo:
    path = todo.pop()
    rel = relative(path)
    if rel in closure:
        continue
    s = code(path)
    assert not re.search(r"\b(sorry|sorryAx|admit|unsafe|native_decide)\b|^\s*(?:private\s+|public\s+)?axiom\s", s, re.MULTILINE), rel
    imports = re.findall(r"^(?:public )?import\s+(\S+)", s, re.MULTILINE)
    assert not (set(imports) & banned), rel
    closure[rel] = {"sha256": sha(path), "imports": imports}
    pins[rel] = sha(path)
    for name in imports:
        if name.startswith("Champion."):
            dep = overlay.get(name, project / (name.replace(".", "/") + ".lean"))
            assert dep.is_file(), str(dep)
            todo.append(dep)
        else:
            external.add(name)
texts = {name: code(out / (name + ".lean")) for name in files}
joined = "\n".join(texts.values())
assert not re.search(r"\b(structure|inductive|opaque|Classical\.choose|Function\.Injective)\b", joined)
declarations = {m for s in texts.values() for m in re.findall(r"^(?:private )?(?:def|theorem|abbrev)\s+(\w+)", s, re.MULTILINE)}
audit = json.loads((out / "binder-audit.json").read_text(encoding="utf-8-sig"))
assert declarations == {row["declaration"] for row in audit["rows"]}
assert all(row["bin"] in {"SOURCE", "TYPING"} for row in audit["rows"])
assert len(declarations) == 46

def section(s, name):
    hit = re.search(r"^(?:private )?(?:def|theorem|abbrev)\s+" + name + r"\b", s, re.MULTILINE)
    assert hit, name
    rest = s[hit.start():]
    following = re.search(r"\n(?:private )?(?:def|theorem|abbrev)\s+", rest)
    return rest[:following.start()] if following else rest
encoding = section(texts["FoundationFormulas"], "encodeFormula")
assert all("| ." + tag in encoding for tag in ("falsum", "eq", "lt", "imp", "all"))
reading = section(texts["FoundationFormulas"], "readFormula")
assert all("." + tag in reading for tag in ("verum", "falsum", "rel", "nrel", "and", "or", "all", "exs"))
support = section(texts["FoundationFormulaSupport"], "readFormula_support")
assert all("| " + case in support for case in ("hverum", "hfalsum", "hrel", "hnrel", "hand", "hor", "hall", "hexs"))
consumers = {
    "readAtom_rewrite_subst": "readTerm_rewrite_subst",
    "readAtom_subst_last": "readTerm_subst_last",
    "readAtom_q_subst_last": "readTerm_q_subst_last",
    "readAtom_free": "readTerm_free",
    "formula_subst_last_all": "q_subst_last",
    "formula_subst_last_exs": "q_subst_last",
    "formula_free_all": "Rew.q_free",
    "formula_free_exs": "Rew.q_free",
    "formula_shift_all": "Rew.q_shift",
    "formula_shift_exs": "Rew.q_shift",
    "exportShiftedReadback": "readFormula_shift_eigenfresh",
}
for name, dependency in consumers.items():
    assert dependency in section(texts["FoundationFormulaOperations"], name)
cap = texts["FoundationFormulaCapture"]
assert "normalize (readFormula names" in section(cap, "prepareReadFormula")
assert "substResultOfBoundFresh" in section(cap, "preparedSubstitution")
assert "prepareReadFormula_fresh_term" in section(cap, "preparedSubstitution")
inst = section(cap, "instantiatePreparedReadback")
for dependency in ["Derivation.mp", ".forward", "Derivation.generalize",
                   "Derivation.instantiate", ".property"]:
    assert dependency in inst
assert "prepared_shift_eigenfresh" in section(cap, "exportPreparedShiftedReadback")
assert sha(project / "Champion/EFA303/Proof/FoundationTerms.lean") == expected["lanes/efa-lean/Proof/FoundationTerms.lean"]
elapsed = time.perf_counter() - start
assert elapsed < 25
new_bytes = sum(p.stat().st_size for p in out.iterdir() if p.is_file())
assert new_bytes < 3 * 1024 * 1024
assert len(joined.split()) < 50000
(out / "input-pins.json").write_text(json.dumps(pins, indent=2) + "\n", encoding="utf-8")
result = {
    "status": "STATIC_SOURCE_CHECK_PASS_NOT_ELABORATION",
    "elapsed_seconds": elapsed,
    "generated_terms": 0,
    "new_source_bytes": sum((out / (name + ".lean")).stat().st_size for name in files),
    "source_declarations": len(declarations),
    "binder_counts": audit["binder_counts"],
    "source_modules": {name: {"path": relative(out / (name + ".lean")), "sha256": sha(out / (name + ".lean"))} for name in files},
    "champion_import_closure": closure,
    "external_imports_not_elaborated": sorted(external),
    "virtual_source_overlay": {name: relative(path) for name, path in overlay.items()},
    "DRAFT_ANCHORS": {"efa": 3, "manifest_total": len(manifest["anchors"]), "state": "FROZEN_UNPROVED"},
    "UNREGISTERED_SORRIES": {"found": 0, "scope": "four new sources and listed Champion source closure; textual scan only"},
    "DRAFT_IMPORT_VIOLATIONS": {"found": 0, "scope": "same listed source closure"},
    "SEALED_THIS_TURN": 0,
    "no_build_replay_or_cloud_action": True,
}
(out / "source-check.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
print(json.dumps({"status": result["status"], "seconds": elapsed,
    "modules": result["source_modules"], "closure_files": len(closure),
    "declarations": len(declarations), "binder_counts": audit["binder_counts"]}))
