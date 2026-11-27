from __future__ import annotations
import hashlib, json, re, time
from pathlib import Path

started = time.perf_counter()
out = Path(__file__).resolve().parent
prior = out.parent
nnf = prior.parent
formula = nnf.parent
ancestor = formula.parent
root = out.parents[6]
project = root / "lanes/champion-lean-build/project"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
rel = lambda p: p.relative_to(root).as_posix()
pins = {}
def pin(path, expected=None):
    digest = sha(path)
    if expected is not None:
        assert digest == expected, (rel(path), digest, expected)
    pins[rel(path)] = digest
    return digest

prior_handoff = prior / "handoff.json"
pin(prior_handoff, "b21eff55cea26b73a104ba900a8dd71001149bf5b63623abf8b89ea5a581069f")
for name, digest in json.loads(prior_handoff.read_text(encoding="utf-8-sig"))["files"].items():
    pin(prior / name, digest)
for name, digest in json.loads((prior / "input-pins.json").read_text(encoding="utf-8-sig")).items():
    pin(root / name, digest)
extras = {
    "lanes/pra-lean/source-completion-20261119/efa-substitution-independent-review/independent-review.txt": "bb49e4e73162076113cf7200b5dc27f0cd2c07fec47a36420ba04c09a81ea63c",
    "lanes/pra-lean/source-completion-20261119/efa-substitution-independent-review/handoff.json": "564eefda5a3986101fa77abc0b73f29626cbb2649d3b15c13eff8a819201eb6d",
    "review/champion-source-components-stage5-accepted-20261119.json": "b024161bbad4df7b6b9e378032e9c9813db86515b01b2bff4f6d303385993d4b",
    "review/champion-stage5-source-integration-20261119/prospective-source-map.json": "5fbbcbbf3a8f0731ebf49cd66455acd231f9e9dc08a714ec414476d3bedf3cf0",
}
for name, digest in extras.items():
    pin(root / name, digest)
manifest_path = root / "targets/champions-manifest.json"
pin(manifest_path, "9cb6ce8dffcf673e0842b420b2fc26008c9722c945e9196e1cb5a2efeefc2bf7")
manifest = json.loads(manifest_path.read_text(encoding="utf-8-sig"))
for a in manifest["anchors"]:
    assert a["state"] == "DRAFT_SORRY" and a["proof_status"] == "FROZEN_UNPROVED"
    pin(root / a["path"], a["full_file_sha256"])
for d in manifest["definitions"]:
    pin(root / d["path"], d["sha256"])
bb_path = root / "targets/manifest.json"
pin(bb_path)
bb = json.loads(bb_path.read_text(encoding="utf-8-sig"))
for a in bb["anchors"]:
    assert a["state"] == "SEALED" and a["proof_status"] == "PROVED"
    pin(root / a["path"], a["sealed_sha256"])
assert len(bb["anchors"]) == 3

files = ["RendererAlphaPreparation", "RendererAmbientTerms", "RendererAmbientFormulas", "FaithfulRendererChoice"]
expected = dict(zip(files, [
    "51ee02827f452a2ab8863ac968bf4bc2f7ddbce21dd2568941d207a3528b1eab",
    "75cb3ceea562fceb63f831ac50cb63e6240ebe4d348fd255cf487e6622e7d777",
    "124ded98249a81ab329f442a993bad444f693ac0ef9a2e0955ead1eb5299722f",
    "e99eaf7dfc1035846dee9e786addb354b9c969f53cabac0b6004aa9faf45435c",
]))
overlay = {}
for directory, names in [
    (out, files),
    (prior, ["NamedSubstitutionTransport", "NamedQuantifierSubstitution", "FoundationPreparedSubstitution"]),
    (nnf, ["FoundationFormulaNegation", "FoundationFormulaImplication"]),
    (formula, ["FoundationFormulas", "FoundationFormulaSupport", "FoundationFormulaOperations", "FoundationFormulaCapture"]),
    (ancestor, ["FoundationTermSubstitution"]),
    (ancestor / "bound-term-operations", ["FoundationTermRenaming", "FoundationBoundTermSubstitution"]),
]:
    for name in names:
        overlay["Champion.EFA303.Proof." + name] = directory / (name + ".lean")
for name in files:
    pin(out / (name + ".lean"), expected[name])

def code(path):
    s = path.read_text(encoding="utf-8-sig")
    s = re.sub(r"/-.*?-/", lambda m: "\n" * m.group().count("\n"), s, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", "", s)
banned = {a["module"] for a in manifest["anchors"]} | {a["provider_module"] for a in manifest["anchors"]}
todo = [("Champion.EFA303.Proof." + name, out / (name + ".lean")) for name in files]
closure, external = {}, set()
while todo:
    module, path = todo.pop()
    if module in closure:
        continue
    s = code(path)
    assert not re.search(r"\b(sorry|sorryAx|admit|unsafe|native_decide)\b|^\s*(?:private\s+|public\s+)?axiom\s", s, re.MULTILINE), module
    imports = re.findall(r"^(?:public )?import\s+(\S+)", s, re.MULTILINE)
    assert not set(imports) & banned, module
    closure[module] = {"path":rel(path), "sha256":pin(path), "imports":imports}
    for dependency in imports:
        if dependency.startswith("Champion."):
            dep = overlay.get(dependency, project / (dependency.replace(".", "/") + ".lean"))
            assert dep.is_file(), dependency
            todo.append((dependency, dep))
        else:
            external.add(dependency)
texts = {name: code(out / (name + ".lean")) for name in files}
joined = "\n".join(texts.values())
assert not re.search(r"\b(structure|inductive|opaque|Classical\.choice|Classical\.choose|noncomputable|Function\.Injective)\b", joined)
assert all("@[expose] public section" in s for s in texts.values())

roles = {
 "rendererTrans":"compose each actual implication in opposite order for the reverse direction",
 "rendererSymm":"swap the two supplied actual finite proofs",
 "rendererNeg":"finite contraposition with the two inputs exchanged",
 "rendererImp":"actual implication congruence, antecedent contravariance",
 "rendererAll":"actual allCongr and its paid eigenvariable condition",
 "rendererExists":"neg/all/neg of actual proof inputs",
 "rendererConj":"neg/imp/neg of actual proof inputs",
 "formulaNames_absent_of_free_bound":"five-constructor free/bound/name decomposition",
 "alphaNormalAll":"normalize; obtain actual fresh all names; NamedAlpha forward/backward; allCongr",
 "alphaNormalExists":"actual alphaNormalAll on negative body; negative result identity; contraposition",
 "normalSubst_conj":"normalSubst_imp and actual negative result identity",
 "renameLabels":"pointwise replacement in the arbitrary vector",
 "renameLabels_head":"Fin.cases; retained-label absence controls only the tail",
 "renameLabels_cons_of_ne":"Fin.cases; actual head inequality preserves head",
 "readTerm_renameLabels":"all Semiterm constructors; actual free-source absence selects fvar branch",
 "normalSubstResult_falsum":"actual computed substitution property and Option.some injectivity",
 "normalSubst_readAtom_ambient":"both actual relation symbols and both arbitrary term positions",
 "readFormula_renameAmbient":"all eight actual formula constructors; three strictly smaller-body IH calls per quantifier",
 "readFormula_fresh_of_support":"actual arbitrary readFormula support disjunction",
 "faithfulRendererChoiceAll":"computed alphaNormalAll plus ambient-body theorem, including equal labels",
 "faithfulRendererChoiceExists":"computed alphaNormalExists plus ambient-body theorem, including equal labels",
 "readFormula_all_with_label":"actual binderName_ne/not_free feed faithfulRendererChoiceAll",
 "readFormula_exists_with_label":"actual binderName_ne/not_free feed faithfulRendererChoiceExists",
 "commonRendererLabel":"actual finite freshName over target, replacement, labels, body free support and reserve",
 "commonRendererLabel_fresh":"freshName_not_mem, Matrix list membership and exact fvarList equivalence",
 "prepared_all_common":"actual preparedSubstitution, normalSubstituteImplication, computed choice, normalSubst_all",
 "prepared_exists_common":"actual preparedSubstitution, normalSubstituteImplication, computed choice, normalSubst_exists",
}
rows, declarations, declaration_records = [], [], []
for module, s in texts.items():
    for m in re.finditer(r"^(?:private )?(?:def|theorem|abbrev)\s+([\w']+)", s, re.MULTILINE):
        name = m.group(1)
        declarations.append(name)
        line = s[:m.start()].count("\n") + 1
        cursor = m.end()
        binder_names = []
        while True:
            while s[cursor].isspace():
                cursor += 1
            if s[cursor] not in "({":
                assert s[cursor] == ":", (name, s[cursor:cursor+80])
                break
            opening = s[cursor]
            stack, end = [opening], cursor + 1
            while stack:
                char = s[end]
                if char in "({[":
                    stack.append(char)
                elif char in ")}]":
                    assert {"(":")", "{":"}", "[":"]"}[stack.pop()] == char
                end += 1
            names, typ = s[cursor+1:end-1].split(":", 1)
            typ = " ".join(typ.split())
            for binder in names.split():
                implicit = opening == "{"
                classification = "TYPING" if implicit and typ == "Nat" else "SOURCE"
                expanded = None
                if "Derivation" in typ:
                    expanded = {
                        "kind":"two explicit finite derivations of the displayed opposite implications",
                        "projections":["p.1/p.2 or q.1/q.2; exact endpoints retained in type"],
                        "not_hidden":"ordinary proof combinator only; no principal renderer theorem accepts this input",
                    }
                elif typ.startswith("∀ i,"):
                    expanded = {"kind":"every actual retained index", "i":"Fin n inferred from names", "condition":typ.split(",",1)[1].strip()}
                elif "FVar?" in typ:
                    expanded = {"kind":"absence of this actual ordinary Foundation free name", "not_encoded_image":True}
                rows.append({
                    "module":"Champion.EFA303.Proof."+module, "declaration":name, "line":line,
                    "binder":binder, "type":typ, "implicit":implicit, "bin":classification,
                    "role":"arity formation" if classification=="TYPING" else roles[name],
                    "expanded":expanded, "source":"source-proof-audit.txt sections 2-8",
                })
                binder_names.append(binder)
            cursor = end
        declaration_records.append({"module":module, "declaration":name, "line":line, "binders":binder_names, "consumer":roles[name]})
assert len(declarations) == 27 and set(declarations) == set(roles)
counts = {name:sum(r["bin"] == name for r in rows) for name in ["SOURCE","STANDING","TYPING","RULED","EXCESS"]}
def section(s, name):
    hit = re.search(r"^(?:private )?(?:def|theorem|abbrev)\s+" + name + r"\b", s, re.MULTILINE)
    assert hit
    rest = s[hit.start():]
    next_decl = re.search(r"\n(?:private )?(?:def|theorem|abbrev)\s+", rest)
    return rest[:next_decl.start()] if next_decl else rest

ambient = section(texts["RendererAmbientFormulas"], "readFormula_renameAmbient")
header = ambient.split(":= by", 1)[0]
assert header.count("Derivation") == 2
assert "(φ : FFormula n)" in header and "(free : ¬ φ.FVar? x)" in header
for case in ["hverum","hfalsum","hrel","hnrel","hand","hor","hall","hexs"]:
    assert "| "+case in ambient
assert "induction φ using Semiformula.rec'" in ambient
for case, next_case, alpha, quant in [
    ("hall","hexs","alphaNormalAll","normalSubst_all"),
    ("hexs",None,"alphaNormalExists","normalSubst_exists"),
]:
    part = ambient.split("| "+case,1)[1]
    if next_case:
        part = part.split("| "+next_case,1)[0]
    assert part.count(":= ih ") == 3
    for token in [alpha, quant, "normalSubstituteImplication", "freshName_not_mem",
                  "renameLabels_head", "renameLabels_cons_of_ne", "binderName_not_free",
                  "rendererSymm rightChoice"]:
        assert token in part
    assert "faithfulRendererChoice" not in part
alpha = section(texts["RendererAlphaPreparation"], "alphaNormalAll")
for token in ["mem_freeVars_normalize_iff","normalSubst_boundFresh",
              "formulaNames_absent_of_free_bound","NamedAlpha.alphaForward","NamedAlpha.alphaBackward",
              "result.property","normal.forward","normal.backward"]:
    assert token in alpha
for name in ["faithfulRendererChoiceAll","faithfulRendererChoiceExists"]:
    part = section(texts["FaithfulRendererChoice"], name)
    assert part.split(":= by",1)[0].count("Derivation") == 2
    for token in ["by_cases same : a = b","readFormula_fresh_of_support","readFormula_renameAmbient","renameLabels_head"]:
        assert token in part
for name in ["prepared_all_common","prepared_exists_common"]:
    part = section(texts["FaithfulRendererChoice"], name)
    h = part.split(":= by",1)[0]
    assert h.count("Derivation") == 2 and "preparedSubstitution names" in h
    assert not any(r["declaration"] == name and (r["type"].startswith("∀") or "Derivation" in r["type"] or "¬" in r["type"]) for r in rows)
    for token in ["commonRendererLabel_fresh","normalSubstituteImplication","normalSubstResult_eq_prepared"]:
        assert token in part

audit = {
 "status":"PRODUCER_SOURCE_AUDIT_PENDING_INDEPENDENT_REVIEW_AND_LEAN",
 "scope":"Every explicit and implicit top-level input of 27 declarations; nested retained-index and proof-pair inputs expanded per row.",
 "binder_counts":counts, "binder_rows":len(rows),
 "carrier_expansion":{
    "FFormula n":"FFL.FirstOrder.Semiformula actual EFA language Nat n, all eight NNF constructors",
    "FTerm n":"FFL.FirstOrder.Semiterm actual EFA language Nat n, all symbol constructors",
    "Formula":"literal frozen EFA1 five-constructor named grammar",
    "Derivation":"literal frozen finite EFA1 derivation data, not provability oracle",
    "normalSubstResult":"computed output subtype with actual partial-substitution success; never caller-supplied",
    "proof_pairs":"ordinary explicit SOURCE premises only in seven general proof combinators; each actual renderer comparison computed",
 },
 "principal_renderer_no_comparison_input":True,
 "no_injectivity_or_encoded_image_restriction":True,
 "declarations":declaration_records, "rows":rows,
}
(out / "binder-audit.json").write_text(json.dumps(audit,indent=2)+"\n",encoding="utf-8")
(out / "input-pins.json").write_text(json.dumps(pins,indent=2)+"\n",encoding="utf-8")
elapsed = time.perf_counter() - started
assert elapsed < 25
result = {
 "status":"STATIC_SOURCE_CHECK_PASS_NOT_ELABORATION",
 "elapsed_seconds":elapsed,"generated_terms":0,
 "new_source_bytes":sum((out/(name+".lean")).stat().st_size for name in files),
 "new_source_whitespace_tokens":len(joined.split()),
 "new_declarations":len(declarations),"binder_rows":len(rows),"binder_counts":counts,
 "modules":{name:closure["Champion.EFA303.Proof."+name] for name in files},
 "champion_import_closure":closure,"external_frontier_not_elaborated":sorted(external),
 "virtual_source_overlay":{name:rel(path) for name,path in overlay.items()},
 "checked_pin_count":len(pins),
 "faithful_renderer_choice":"SOURCE CONSTRUCTION COMPLETE; independent review and elaboration pending",
 "full_foundation_rewrite_comparison":"OPEN, arbitrary term substitution/readback is not this theorem",
 "prior_substitution_status":"independently source reviewed and root stage5 source accepted; uncompiled",
 "DRAFT_ANCHORS":{"efa":3,"total":len(manifest["anchors"]),"state":"FROZEN_UNPROVED","unchanged":True},
 "BB196_SEALED_UNCHANGED":3,
 "UNREGISTERED_SORRIES":{"found":0,"scope":"four new sources plus listed Champion source closure; textual only"},
 "DRAFT_IMPORT_VIOLATIONS":{"found":0,"scope":"same listed closure"},
 "SEALED_THIS_TURN":0,"builds":0,"replays":0,"remote_actions":0,
}
(out / "source-check.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
assert sum(p.stat().st_size for p in out.iterdir() if p.is_file()) < 3*1024*1024
assert len(joined.split()) < 50000
print(json.dumps({"status":result["status"],"seconds":elapsed,"pins":len(pins),
    "closure":len(closure),"declarations":len(declarations),"binders":len(rows),"binder_counts":counts}))