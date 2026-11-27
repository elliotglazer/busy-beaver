from __future__ import annotations
import hashlib, json, re, time
from pathlib import Path

start = time.perf_counter()
out = Path(__file__).resolve().parent
prior = out.parent
root = out.parents[4]
project = root / "lanes/champion-lean-build/project"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
rel = lambda p: p.relative_to(root).as_posix()
prior_handoff = prior / "handoff.json"
assert sha(prior_handoff) == "44d873de0d389dbd952519e0c2cd689bb0a191bf7355d242a601ac338e4fb8e4"
prior_info = json.loads(prior_handoff.read_text(encoding="utf-8-sig"))
pins = {rel(prior_handoff): sha(prior_handoff)}
for name, digest in prior_info["files"].items():
    path = prior / name
    assert sha(path) == digest, name
    pins[rel(path)] = digest
for name, digest in json.loads((prior / "input-pins.json").read_text(encoding="utf-8-sig")).items():
    assert sha(root / name) == digest, name
    pins[name] = digest
independent = root / "lanes/pra-lean/source-completion-20261119/efa-formula-independent-review/independent-review.txt"
assert sha(independent) == "2a718154040b7278db52b461b1d1dbb9d978e651caec189f68a41fbe800d3304"
pins[rel(independent)] = sha(independent)
manifest_path = root / "targets/champions-manifest.json"
assert sha(manifest_path) == "9cb6ce8dffcf673e0842b420b2fc26008c9722c945e9196e1cb5a2efeefc2bf7"
manifest = json.loads(manifest_path.read_text(encoding="utf-8-sig"))
for anchor in manifest["anchors"]:
    assert anchor["state"] == "DRAFT_SORRY"
    assert sha(root / anchor["path"]) == anchor["full_file_sha256"]
for definition in manifest["definitions"]:
    assert sha(root / definition["path"]) == definition["sha256"]

files = ["FoundationFormulaNegation", "FoundationFormulaImplication"]
overlay = {"Champion.EFA303.Proof." + name: out / (name + ".lean") for name in files}
overlay.update({"Champion.EFA303.Proof." + name: prior / (name + ".lean") for name in
    ["FoundationFormulas", "FoundationFormulaSupport", "FoundationFormulaOperations", "FoundationFormulaCapture"]})
ancestor = prior.parent
overlay.update({
    "Champion.EFA303.Proof.FoundationTermSubstitution": ancestor / "FoundationTermSubstitution.lean",
    "Champion.EFA303.Proof.FoundationTermRenaming": ancestor / "bound-term-operations/FoundationTermRenaming.lean",
    "Champion.EFA303.Proof.FoundationBoundTermSubstitution": ancestor / "bound-term-operations/FoundationBoundTermSubstitution.lean",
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
    key = rel(path)
    if key in closure:
        continue
    s = code(path)
    assert not re.search(r"\b(sorry|sorryAx|admit|unsafe|native_decide)\b|^\s*(?:private\s+|public\s+)?axiom\s", s, re.MULTILINE), key
    imports = re.findall(r"^(?:public )?import\s+(\S+)", s, re.MULTILINE)
    assert not (set(imports) & banned), key
    closure[key] = {"sha256": sha(path), "imports": imports}
    pins[key] = sha(path)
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
assert len(declarations) == 14
assert all(row["bin"] in {"SOURCE", "TYPING"} for row in audit["rows"])
def section(s, name):
    hit = re.search(r"^(?:private )?(?:def|theorem|abbrev)\s+" + name + r"\b", s, re.MULTILINE)
    assert hit, name
    rest = s[hit.start():]
    following = re.search(r"\n(?:private )?(?:def|theorem|abbrev)\s+", rest)
    return rest[:following.start()] if following else rest
neg = texts["FoundationFormulaNegation"]
for name in ["foundation_fvarList_neg", "readBinderNames_neg", "readFormula_neg"]:
    part = section(neg, name)
    assert "Semiformula.rec'" in part
    for case in ["hverum", "hfalsum", "hrel", "hnrel", "hand", "hor", "hall", "hexs"]:
        assert "| " + case in part, (name, case)
comparison = section(neg, "readFormula_neg")
header = comparison.split(":= by", 1)[0]
assert "(φ : FFormula n)" in header and "(names : Fin n → Nat)" in header
assert header.count("Derivation") == 2
assert "binderName_neg" in comparison and "allCongr" in comparison
assert "foundation_fvarList_neg" in section(neg, "binderName_neg")
assert "(readFormula_neg names φ).2" in section(neg, "readFormula_complementary_or")
assert "negateImplication" in section(neg, "readFormula_complementary_or_reverse")
imp = texts["FoundationFormulaImplication"]
assert "readFormula_neg names φ" in section(imp, "readFormula_imp")
assert "impCongr" in section(imp, "readFormula_imp")
assert "Derivation.mp minor (Derivation.mp major" in section(imp, "readFormula_mp")
assert "readFormula_imp stack.get (encodeFormula stack a) (encodeFormula stack b)" in section(imp, "read_encodeFormula_imp")
elapsed = time.perf_counter() - start
assert elapsed < 25
assert sum(p.stat().st_size for p in out.iterdir() if p.is_file()) < 3 * 1024 * 1024
assert len(joined.split()) < 50000
(out / "input-pins.json").write_text(json.dumps(pins, indent=2) + "\n", encoding="utf-8")
result = {
    "status": "STATIC_SOURCE_CHECK_PASS_NOT_ELABORATION",
    "elapsed_seconds": elapsed, "generated_terms": 0,
    "new_source_bytes": sum((out / (name + ".lean")).stat().st_size for name in files),
    "new_declarations": len(declarations), "binder_counts": audit["binder_counts"],
    "modules": {name: {"path": rel(out / (name + ".lean")), "sha256": sha(out / (name + ".lean"))} for name in files},
    "champion_import_closure": closure,
    "external_imports_not_elaborated": sorted(external),
    "virtual_source_overlay": {name: rel(path) for name, path in overlay.items()},
    "DRAFT_ANCHORS": {"efa": 3, "total": len(manifest["anchors"]), "state": "FROZEN_UNPROVED", "unchanged": True},
    "UNREGISTERED_SORRIES": {"found": 0, "scope": "two new sources and listed Champion source closure; textual scan"},
    "DRAFT_IMPORT_VIOLATIONS": {"found": 0, "scope": "same listed source closure"},
    "SEALED_THIS_TURN": 0,
    "no_build_replay_or_cloud_action": True,
}
(out / "source-check.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
print(json.dumps({"status": result["status"], "seconds": elapsed,
    "modules": result["modules"], "closure_files": len(closure),
    "declarations": len(declarations), "binder_counts": audit["binder_counts"]}))
