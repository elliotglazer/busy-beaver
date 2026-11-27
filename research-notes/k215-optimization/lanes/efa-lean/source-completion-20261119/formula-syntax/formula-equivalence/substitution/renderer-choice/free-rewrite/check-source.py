from __future__ import annotations
import hashlib, json, re, time
from pathlib import Path

started = time.perf_counter()
out = Path(__file__).resolve().parent
renderer = out.parent
prior = renderer.parent
nnf = prior.parent
formula = nnf.parent
ancestor = formula.parent
root = out.parents[7]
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

prior_handoff = renderer / "handoff.json"
pin(prior_handoff, "7c40f721fff88f260ab253352edf0900e31201cbc982ed38cac7a8278c4d33bc")
for name, digest in json.loads(prior_handoff.read_text(encoding="utf-8-sig"))["files"].items():
    pin(renderer / name, digest)
for name, digest in json.loads((renderer / "input-pins.json").read_text(encoding="utf-8-sig")).items():
    pin(root / name, digest)
extras = {
    "lanes/integration/efa-renderer-choice-independent-review-20261119/independent-review-v1.txt": "c47a53e0144799c6dc6ce89f760b0651c7794a3b5f8ff6d6516a1a7afc961fe1",
    "lanes/integration/efa-renderer-choice-independent-review-20261119/handoff-v1.json": "f03b9567e6fff9b188705ad5fc94b33fcdcd61eb500edd3eb14d90fc5dab55bb",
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

files = ["FoundationFreeRewriteOperations","FoundationFreeRewriteComparison","FoundationFreeRewriteConsumers"]
overlay = {}
for directory, names in [
    (out, files),
    (renderer, ["RendererAlphaPreparation","RendererAmbientTerms","RendererAmbientFormulas","FaithfulRendererChoice"]),
    (prior, ["NamedSubstitutionTransport","NamedQuantifierSubstitution","FoundationPreparedSubstitution"]),
    (nnf, ["FoundationFormulaNegation","FoundationFormulaImplication"]),
    (formula, ["FoundationFormulas","FoundationFormulaSupport","FoundationFormulaOperations","FoundationFormulaCapture"]),
    (ancestor, ["FoundationTermSubstitution"]),
    (ancestor / "bound-term-operations", ["FoundationTermRenaming","FoundationBoundTermSubstitution"]),
]:
    for name in names:
        overlay["Champion.EFA303.Proof." + name] = directory / (name + ".lean")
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
 "freeRewrite":"literal Rew.rewrite at the displayed conditional variable assignment",
 "q_freeRewrite":"actual Foundation Rew.q_rewrite, function extensionality, and bShift_fvar",
 "formula_freeRewrite_all":"actual rewAux all clause and q_freeRewrite",
 "formula_freeRewrite_exists":"actual rewAux exs clause and q_freeRewrite",
 "normalSubstResult_falsum_term":"actual computed substitution property and Option.some injectivity",
 "normalSubst_readAtom_freeRewrite":"actual atomic normalizer and unchanged readAtom_rewrite_subst on arbitrary terms",
 "normalSubst_readFormula_freeRewrite":"all eight constructors; actual q lift, source/target common renderer proofs and smaller-body IH",
 "preparedSubstitution_freeRewrite":"general comparison at the exact old reserved list; actual Option-result equality",
 "preparedSubstitution_freeRewrite_empty":"actual arity-zero specialization; Fin.elim0 pays retained-index condition",
 "freeRewriteReadback_of_prepared":"ordinary finite prepared-output theorem consumed by frozen MP and computed forward comparison",
 "prepared_of_freeRewriteReadback":"ordinary finite exact rewritten-readback theorem consumed by frozen MP and computed reverse comparison",
 "instantiateReadback_freeRewrite":"computed normalize.forward, actual instantiate success, general comparison and finite composition",
 "specializeReadback_freeRewrite":"ordinary finite universal theorem consumed by frozen MP and computed instantiation proof",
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
                        "kind":"one explicit ordinary finite theorem proof at the displayed endpoint",
                        "consumer":"frozen MP with the computed comparison or computed instantiation theorem",
                        "not_hidden":"only three downstream theorem consumers accept proof inputs; principal bridge has no proof input",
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
assert len(declarations) == 13 and set(declarations) == set(roles)
counts = {name:sum(r["bin"] == name for r in rows) for name in ["SOURCE","STANDING","TYPING","RULED","EXCESS"]}
def section(s, name):
    hit = re.search(r"^(?:private )?(?:def|theorem|abbrev)\s+" + name + r"\b", s, re.MULTILINE)
    assert hit
    rest = s[hit.start():]
    next_decl = re.search(r"\n(?:private )?(?:def|theorem|abbrev)\s+", rest)
    return rest[:next_decl.start()] if next_decl else rest

ops = texts["FoundationFreeRewriteOperations"]
q = section(ops,"q_freeRewrite")
for token in ["Rew.q_rewrite","congrArg Rew.rewrite","funext y","Rew.bShift_fvar","by_cases same"]:
    assert token in q
for name in ["formula_freeRewrite_all","formula_freeRewrite_exists"]:
    assert "rw [q_freeRewrite]" in section(ops,name)
atom = section(ops,"normalSubst_readAtom_freeRewrite")
for token in ["cases r <;> rfl","Option.some.inj",".property.symm.trans","readAtom_rewrite_subst"]:
    assert token in atom

comparison = section(texts["FoundationFreeRewriteComparison"],"normalSubst_readFormula_freeRewrite")
h = comparison.split(":= by",1)[0]
assert h.count("Derivation") == 2
for token in ["(φ : FFormula n)","(u : FTerm n)","(reserve : List Nat)","(boundFresh : ∀ i, names i ≠ x)"]:
    assert token in h
assert "induction φ using Semiformula.rec'" in comparison
for case in ["hverum","hfalsum","hrel","hnrel","hand","hor","hall","hexs"]:
    assert "| "+case in comparison
for case,next_case,prepared,choice,lift in [
    ("hall","hexs","prepared_all_common","readFormula_all_with_label","formula_freeRewrite_all"),
    ("hexs",None,"prepared_exists_common","readFormula_exists_with_label","formula_freeRewrite_exists"),
]:
    part = comparison.split("| "+case,1)[1]
    if next_case:
        part = part.split("| "+next_case,1)[0]
    assert part.count(":= ih ") == 1
    for token in ["rewritten.fvarList ++ reserve","commonRendererLabel_fresh",
                  "mem_fvarList_iff_fvar?","| zero => exact fresh.1","| succ i => exact boundFresh i",
                  "Rew.bShift u","readTerm_bShift","preparedSubstitution_change_reserve",
                  prepared,choice,lift,"rendererSymm targetToCommon"]:
        assert token in part
    assert "normalSubst_readFormula_freeRewrite" not in part

consumers = texts["FoundationFreeRewriteConsumers"]
exact = section(consumers,"preparedSubstitution_freeRewrite")
assert exact.split(":= by",1)[0].count("Derivation") == 2
for token in ["(preparedSubstitution names φ x (readTerm names u)).val",
              "Rew.rewrite (fun y => if y = x then u else Semiterm.fvar y)",
              "normalSubstResult_eq_prepared","φ.fvarList ++ Matrix.toList names"]:
    assert token in exact
for name in ["normalSubst_readFormula_freeRewrite","preparedSubstitution_freeRewrite","instantiateReadback_freeRewrite"]:
    inputs = [r for r in rows if r["declaration"] == name]
    assert not any("Derivation" in r["type"] for r in inputs)
    logical = [r for r in inputs if r["type"].startswith("∀") or "¬" in r["type"]]
    assert len(logical) == 1 and logical[0]["binder"] == "boundFresh"
assert "fun i => Fin.elim0 i" in section(consumers,"preparedSubstitution_freeRewrite_empty")
inst = section(consumers,"instantiateReadback_freeRewrite")
for token in ["allCongr","normal.forward","Derivation.instantiate","result.property",
              "normalSubst_readFormula_freeRewrite","compose normalized"]:
    assert token in inst
assert "Derivation.mp p" in section(consumers,"specializeReadback_freeRewrite")
assert len(closure) == 31

audit = {
 "status":"PRODUCER_SOURCE_AUDIT_PENDING_INDEPENDENT_REVIEW_AND_LEAN",
 "scope":"Every top-level explicit/implicit input of all 13 declarations, with retained-index and ordinary proof premises expanded",
 "binder_rows":len(rows),"binder_counts":counts,
 "carrier_expansion":{
    "FFormula n":"arbitrary actual Semiformula over exact EFA language, Nat free names and n bound indices",
    "FTerm n":"arbitrary actual Semiterm over exact EFA language, no replacement freshness restriction",
    "names":"arbitrary Fin n -> Nat, repetitions permitted",
    "Derivation":"literal finite frozen EFA1 derivation; input only to three final theorem consumers",
    "freeRewrite":"transparent exact Rew.rewrite(fun y => if y=x then u else Semiterm.fvar y)",
 },
 "principal_logical_premise":"only forall retained i, names i != x",
 "no_encoded_image_or_injectivity_condition":True,
 "declarations":declaration_records,"rows":rows,
}
(out/"binder-audit.json").write_text(json.dumps(audit,indent=2)+"\n",encoding="utf-8")
(out/"input-pins.json").write_text(json.dumps(pins,indent=2)+"\n",encoding="utf-8")
elapsed = time.perf_counter()-started
assert elapsed < 25
result = {
 "status":"STATIC_SOURCE_CHECK_PASS_NOT_ELABORATION",
 "elapsed_seconds":elapsed,"generated_terms":0,"new_declarations":len(declarations),
 "binder_rows":len(rows),"binder_counts":counts,"checked_pin_count":len(pins),
 "new_source_bytes":sum((out/(name+".lean")).stat().st_size for name in files),
 "new_source_whitespace_tokens":len(joined.split()),
 "modules":{name:closure["Champion.EFA303.Proof."+name] for name in files},
 "champion_import_closure":closure,
 "external_frontier_not_elaborated":sorted(external),
 "virtual_source_overlay":{name:rel(path) for name,path in overlay.items()},
 "free_name_bridge":"SOURCE CONSTRUCTION COMPLETE; independent review/elaboration pending",
 "renderer_dependency":"final handoff 7c40f721... independently conventional-source reviewed at pinned review c47a53e0...; Lean verification still pending",
 "last_index_free_shift_LK":"OPEN; not inferred from the free-name bridge",
 "DRAFT_ANCHORS":{"efa":3,"total":len(manifest["anchors"]),"state":"FROZEN_UNPROVED","unchanged":True},
 "BB196_SEALED_UNCHANGED":3,
 "UNREGISTERED_SORRIES":{"found":0,"scope":"three new modules and listed Champion source closure; textual only"},
 "DRAFT_IMPORT_VIOLATIONS":{"found":0,"scope":"same source closure"},
 "SEALED_THIS_TURN":0,"builds":0,"replays":0,"remote_actions":0,
}
(out/"source-check.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
assert sum(p.stat().st_size for p in out.iterdir() if p.is_file()) < 3*1024*1024
assert len(joined.split()) < 50000
print(json.dumps({"status":result["status"],"seconds":elapsed,"pins":len(pins),
    "closure":len(closure),"declarations":len(declarations),"binders":len(rows),"binder_counts":counts,
    "modules":result["modules"]}))