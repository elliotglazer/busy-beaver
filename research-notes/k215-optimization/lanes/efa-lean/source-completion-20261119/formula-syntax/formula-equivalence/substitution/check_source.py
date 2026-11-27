from __future__ import annotations
import hashlib, json, re, time
from pathlib import Path

start = time.perf_counter()
out = Path(__file__).resolve().parent
nnf = out.parent
formula = nnf.parent
ancestor = formula.parent
root = out.parents[5]
project = root / "lanes/champion-lean-build/project"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
rel = lambda p: p.relative_to(root).as_posix()
prior_handoff = nnf / "handoff.json"
assert sha(prior_handoff) == "50a8035654e2355f12604de67880fb63ef9cfbfd457844ef3147d571d2ebf50a"
pins = {rel(prior_handoff): sha(prior_handoff)}
prior = json.loads(prior_handoff.read_text(encoding="utf-8-sig"))
for name, digest in prior["files"].items():
    path = nnf / name
    assert sha(path) == digest, name
    pins[rel(path)] = digest
for name, digest in json.loads((nnf / "input-pins.json").read_text(encoding="utf-8-sig")).items():
    assert sha(root / name) == digest, name
    pins[name] = digest
extras = {
    "lanes/pra-lean/source-completion-20261119/efa-formula-negation-independent-review/independent-review.txt": "2eccc30bc447c7e6dfba8d3c2a6aade55bb6a45562f7515a9701ebe94fdbf54b",
    "review/efa303-formula-syntax-source-accepted-20261119.json": "4f60adba5f4788e68951e465f2bf2e840c2cfa3370b5428898d3758343d00e5a",
}
for name, digest in extras.items():
    assert sha(root / name) == digest, name
    pins[name] = digest
manifest_path = root / "targets/champions-manifest.json"
assert sha(manifest_path) == "9cb6ce8dffcf673e0842b420b2fc26008c9722c945e9196e1cb5a2efeefc2bf7"
manifest = json.loads(manifest_path.read_text(encoding="utf-8-sig"))
for anchor in manifest["anchors"]:
    assert anchor["state"] == "DRAFT_SORRY"
    assert sha(root / anchor["path"]) == anchor["full_file_sha256"]
for definition in manifest["definitions"]:
    assert sha(root / definition["path"]) == definition["sha256"]
files = ["NamedSubstitutionTransport", "NamedQuantifierSubstitution", "FoundationPreparedSubstitution"]
overlay = {"Champion.EFA303.Proof." + name: out / (name + ".lean") for name in files}
overlay.update({"Champion.EFA303.Proof." + name: nnf / (name + ".lean") for name in
    ["FoundationFormulaNegation", "FoundationFormulaImplication"]})
overlay.update({"Champion.EFA303.Proof." + name: formula / (name + ".lean") for name in
    ["FoundationFormulas", "FoundationFormulaSupport", "FoundationFormulaOperations", "FoundationFormulaCapture"]})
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
assert len(declarations) == 21
assert all(row["bin"] in {"SOURCE", "TYPING"} for row in audit["rows"])
def section(s, name):
    hit = re.search(r"^(?:private )?(?:def|theorem|abbrev)\s+" + name + r"\b", s, re.MULTILINE)
    assert hit, name
    rest = s[hit.start():]
    following = re.search(r"\n(?:private )?(?:def|theorem|abbrev)\s+", rest)
    return rest[:following.start()] if following else rest
transport = texts["NamedSubstitutionTransport"]
primitive = section(transport, "substituteFiniteImplication")
for dependency in ["leftSuccess", "rightSuccess", "Derivation.generalize",
                   "Derivation.instantiate", "Derivation.mp"]:
    assert dependency in primitive
aligned = section(transport, "normalSubstituteImplication")
for dependency in ["left.backward", "right.forward", "substituteFiniteImplication", ".property"]:
    assert dependency in aligned
choice = section(transport, "normalSubst_choice")
assert choice.count("identity a") == 2
assert "Option.some.inj" in section(transport, "normalSubstResult_eq_prepared")
assert "Option.some.inj" in section(transport, "normalSubstResult_neg")
quant = texts["NamedQuantifierSubstitution"]
literal = section(quant, "subst_all_of_success")
for dependency in ["| false", "| true", "hasNat_false_iff_not_mem",
                   "subst_eq_of_not_free", "Option.some.inj", "hasNat_false_of_not_mem"]:
    assert dependency in literal
all_law = section(quant, "normalSubst_all")
for dependency in ["subst_all_of_success", "allCongr", "whole.backward",
                   "whole.forward", "substituteFiniteImplication"]:
    assert dependency in all_law
exists_law = section(quant, "normalSubst_exists")
assert "normalSubst_all" in exists_law and "normalSubstResult_neg" in exists_law
consumers = texts["FoundationPreparedSubstitution"]
for name in ["preparedSubstitution_neg", "preparedSubstitution_imp"]:
    part = section(consumers, name)
    header = part.split(":= by", 1)[0]
    assert "(φ : FFormula n)" in header or "(φ ψ : FFormula n)" in header
    assert "normalSubstResult_eq_prepared" in part
    assert header.count("Derivation") == 2
assert "readFormula_neg names φ" in section(consumers, "normalSubst_readFormula_neg")
assert "readFormula_imp names φ ψ" in section(consumers, "normalSubst_readFormula_imp")
assert "Derivation.mp minor (Derivation.mp major" in section(consumers, "preparedSubstitution_mp")
for name in ["substituted_common_all", "substituted_common_exists"]:
    part = section(consumers, name)
    assert "Rew.bShift u" in part and "readTerm_bShift" in part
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
    "full_foundation_rewrite_comparison": "OPEN: faithful renderer-choice transport not assumed",
    "DRAFT_ANCHORS": {"efa": 3, "total": len(manifest["anchors"]), "state": "FROZEN_UNPROVED", "unchanged": True},
    "UNREGISTERED_SORRIES": {"found": 0, "scope": "three new sources and listed Champion source closure; textual scan"},
    "DRAFT_IMPORT_VIOLATIONS": {"found": 0, "scope": "same listed source closure"},
    "SEALED_THIS_TURN": 0,
    "no_build_replay_or_cloud_action": True,
}
(out / "source-check.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
print(json.dumps({"status": result["status"], "seconds": elapsed,
    "modules": result["modules"], "closure_files": len(closure),
    "declarations": len(declarations), "binder_counts": audit["binder_counts"]}))
