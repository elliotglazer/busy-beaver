"""Bounded source-only checks. Never imports or executes mathematical source."""
from __future__ import annotations
import hashlib, json, re, time
from pathlib import Path

started = time.perf_counter()
out = Path(__file__).resolve().parent
root = next(p for p in out.parents if (p / "targets/champions-manifest.json").is_file())
free = out.parent
renderer = free.parent
prior = renderer.parent
nnf = prior.parent
formula = nnf.parent
ancestor = formula.parent
project = root / "lanes/champion-lean-build/project"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
rel = lambda p: p.relative_to(root).as_posix()
pins = {}
def pin(path, expected=None):
    digest = sha(path)
    if expected is not None:
        assert digest == expected, (rel(path), digest, expected)
    if path.parent != out:
        pins[rel(path)] = digest
    return digest
def write(name, data):
    (out / name).write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")

parent_handoff = free / "handoff.json"
pin(parent_handoff)
handoff = json.loads(parent_handoff.read_text(encoding="utf-8-sig"))
assert handoff["status"] == "SOURCE_PREPARED_PENDING_INDEPENDENT_REVIEW_AND_LEAN"
for name, digest in handoff["files"].items():
    pin(free / name, digest)
for name, digest in json.loads((free / "input-pins.json").read_text(encoding="utf-8-sig")).items():
    pin(root / name, digest)

manifest_path = root / "targets/champions-manifest.json"
pin(manifest_path, "9cb6ce8dffcf673e0842b420b2fc26008c9722c945e9196e1cb5a2efeefc2bf7")
manifest = json.loads(manifest_path.read_text(encoding="utf-8-sig"))
assert len(manifest["anchors"]) == 8
for a in manifest["anchors"]:
    assert a["state"] == "DRAFT_SORRY" and a["proof_status"] == "FROZEN_UNPROVED"
    pin(root / a["path"], a["full_file_sha256"])
for d in manifest["definitions"]:
    pin(root / d["path"], d["sha256"])
bb_path = root / "targets/manifest.json"
pin(bb_path)
bb = json.loads(bb_path.read_text(encoding="utf-8-sig"))
assert len(bb["anchors"]) == 3
for a in bb["anchors"]:
    assert a["state"] == "SEALED" and a["proof_status"] == "PROVED"
    pin(root / a["path"], a["sealed_sha256"])

files = ["FoundationLastSubstitutionOperations", "FoundationLastSubstitutionComparison", "FoundationLastSubstitutionConsumers"]
overlay = {}
for directory, names in [
    (out, files),
    (free, ["FoundationFreeRewriteOperations", "FoundationFreeRewriteComparison", "FoundationFreeRewriteConsumers"]),
    (renderer, ["RendererAlphaPreparation", "RendererAmbientTerms", "RendererAmbientFormulas", "FaithfulRendererChoice"]),
    (prior, ["NamedSubstitutionTransport", "NamedQuantifierSubstitution", "FoundationPreparedSubstitution"]),
    (nnf, ["FoundationFormulaNegation", "FoundationFormulaImplication"]),
    (formula, ["FoundationFormulas", "FoundationFormulaSupport", "FoundationFormulaOperations", "FoundationFormulaCapture"]),
    (ancestor, ["FoundationTermSubstitution"]),
    (ancestor / "bound-term-operations", ["FoundationTermRenaming", "FoundationBoundTermSubstitution"]),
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
    closure[module] = {"path": rel(path), "sha256": pin(path), "imports": imports}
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
assert all(s.startswith("module\n") and "@[expose] public section" in s for s in texts.values())

roles = {
    "normalSubst_readAtom_substLast": "actual atom output via unchanged readAtom_subst_last and normalSubstResult.property",
    "normalSubst_readFormula_substLast": "arbitrary-formula recursive comparison at exact source arity n+1 and target arity n",
    "preparedSubstitution_substLast": "comparison at the exact old preparedSubstitution value and its actual reserve",
    "instantiateReadback_substLast": "finite named universal instantiation, normalized internally, consumed by the full comparison",
    "instantiateFoundationAll_substLast": "actual Foundation universal instantiation at target arity zero, where first index equals last",
    "instantiateFoundationAll_substLast_fresh": "same actual Foundation endpoint with source name computed and freshness proved",
}
rows, declarations = [], []
for module, s in texts.items():
    for m in re.finditer(r"^(?:private )?(?:def|theorem|abbrev)\s+(\S+)", s, re.MULTILINE):
        name = m.group(1)
        assert name in roles, name
        line, cursor, names_out = s[:m.start()].count("\n") + 1, m.end(), []
        while True:
            while s[cursor].isspace():
                cursor += 1
            if s[cursor] not in "({":
                assert s[cursor] == ":", (name, s[cursor:cursor+50])
                break
            opening, stack, end = s[cursor], [s[cursor]], cursor + 1
            while stack:
                char = s[end]
                if char in "({[":
                    stack.append(char)
                elif char in ")}]":
                    assert {"(": ")", "{": "}", "[": "]"}[stack.pop()] == char
                end += 1
            names, typ = s[cursor+1:end-1].split(":", 1)
            typ = " ".join(typ.split())
            for binder in names.split():
                implicit = opening == "{"
                classification = "TYPING" if implicit and typ == "Nat" else "SOURCE"
                assert "Derivation" not in typ, (name, binder)
                expanded = None
                if typ.startswith("∀ i,"):
                    expanded = {"i": "each actual retained index Fin n", "condition": "names i != x", "reason": "retained indices survive literal last-index substitution"}
                elif "FVar?" in typ:
                    expanded = {"condition": "source formula has no ordinary Foundation free x", "reason": "literal bound substitution fixes free names; named substitution must agree"}
                rows.append({"module": "Champion.EFA303.Proof."+module, "declaration": name,
                    "line": line, "binder": binder, "type": typ, "implicit": implicit,
                    "bin": classification, "role": "arity formation" if classification == "TYPING" else roles[name],
                    "expanded": expanded, "source": "source-proof-audit.txt sections 1-8"})
                names_out.append(binder)
            cursor = end
        declarations.append({"module": module, "declaration": name, "line": line, "binders": names_out, "consumer": roles[name]})
assert len(declarations) == 6 and {d["declaration"] for d in declarations} == set(roles)
counts = {b: sum(r["bin"] == b for r in rows) for b in ["SOURCE", "STANDING", "TYPING", "RULED", "EXCESS"]}
comparison = texts["FoundationLastSubstitutionComparison"]
for case in ["verum", "falsum", "rel", "nrel", "and", "or", "all", "exs"]:
    assert "  | " + case in comparison
assert "(φ : FFormula (n + 1))" in comparison and "(u : FTerm n)" in comparison
assert "(boundFresh : ∀ i, names i ≠ x) (freeFresh : ¬ φ.FVar? x)" in comparison
assert "termination_by φ.complexity" in comparison
for case, end_case, prepared, choice, exact_q in [
    ("all body", "exs body", "prepared_all_common", "readFormula_all_with_label", "formula_subst_last_all"),
    ("exs body", None, "prepared_exists_common", "readFormula_exists_with_label", "formula_subst_last_exs"),
]:
    part = comparison.split("  | " + case + " =>", 1)[1]
    if end_case:
        part = part.split("  | " + end_case + " =>", 1)[0]
    for token in ["rewritten.fvarList ++ reserve", "commonRendererLabel (names <: x)",
                  "mem_fvarList_iff_fvar?", "Matrix.rightConcat_castSucc",
                  "normalSubst_readFormula_substLast", "(z :> names) body x (Rew.bShift u)",
                  "← Matrix.vecCons_assoc", "readTerm_bShift",
                  "preparedSubstitution_change_reserve", prepared, choice, exact_q,
                  "rendererSymm targetToCommon"]:
        assert token in part, (case, token)
cons = texts["FoundationLastSubstitutionConsumers"]
for token in ["normalSubstResult_eq_prepared", "Matrix.toList (names <: x)",
              "Derivation.instantiate", "result.property", "allCongr",
              "readFormula_all_with_label", "binderName_not_free"]:
    assert token in cons, token
for d in ["normalSubst_readFormula_substLast", "preparedSubstitution_substLast", "instantiateReadback_substLast"]:
    logical = [r for r in rows if r["declaration"] == d and (r["type"].startswith("∀") or "¬" in r["type"])]
    assert [r["binder"] for r in logical] == ["boundFresh", "freeFresh"]
fresh_inputs = [r for r in rows if r["declaration"] == "instantiateFoundationAll_substLast_fresh"]
assert [r["binder"] for r in fresh_inputs] == ["φ", "u", "reserve"]
assert not any("¬" in r["type"] or "∀" in r["type"] for r in fresh_inputs)

write("binder-audit.json", {
    "status": "PRODUCER_SOURCE_AUDIT_PENDING_INDEPENDENT_REVIEW_AND_LEAN",
    "scope": "Every explicit and implicit binder of six declarations; all proof-facing source conditions expanded",
    "binder_rows": len(rows), "binder_counts": counts,
    "carrier_expansion": {"source": "actual FFormula (n+1)", "replacement": "arbitrary actual FTerm n",
        "names": "arbitrary Fin n -> Nat; repeats allowed", "substitution": "literal Rew.subst (Semiterm.bvar <: u)",
        "Derivation": "finite frozen EFA1 derivation; never an input in this packet"},
    "principal_logical_premises": ["all retained names differ from x", "original formula has no free x"],
    "final_closed_arity_consumer": "computed binderName discharges source free-name avoidance; no logical premise remains",
    "declarations": declarations, "rows": rows})
write("input-pins.json", pins)
artifact_files = [p for p in out.iterdir() if p.is_file() and p.name not in {"source-check.json", "handoff.json"}]
artifact_bytes = sum(p.stat().st_size for p in artifact_files)
artifact_tokens = sum(len(p.read_text(encoding="utf-8").split()) for p in artifact_files)
assert artifact_bytes < 3 * 1024 * 1024 and artifact_tokens < 50000
elapsed = time.perf_counter() - started
assert elapsed < 25
result = {
    "status": "STATIC_SOURCE_CHECK_PASS_NOT_ELABORATION",
    "elapsed_seconds": elapsed, "new_declarations": len(declarations), "binder_rows": len(rows),
    "binder_counts": counts, "checked_input_pins": len(pins), "generated_terms": 0,
    "artifact_bytes_before_report_and_handoff": artifact_bytes,
    "artifact_whitespace_tokens_before_report_and_handoff": artifact_tokens,
    "champion_source_closure_modules": len(closure), "source_closure": closure,
    "external_imports": sorted(external),
    "parent_free_rewrite_status": "PENDING_INDEPENDENT_REVIEW_UNCOMPILED",
    "no_source_machine_lean_lake_replay_or_remote_execution": True,
    "DRAFT_ANCHORS": 8, "BB196_SEALED_UNCHANGED": 3, "SEALED_THIS_TURN": 0,
    "UNREGISTERED_SORRIES": {"found": 0, "scope": "three new modules and recursively resolved Champion source imports"},
    "DRAFT_IMPORT_VIOLATIONS": {"found": 0, "scope": "same prospective source closure"},
    "mathematical_validity_checked_by_this_program": False}
write("source-check.json", result)
print(json.dumps({k: result[k] for k in ["status", "elapsed_seconds", "new_declarations",
    "binder_rows", "binder_counts", "checked_input_pins", "champion_source_closure_modules",
    "artifact_bytes_before_report_and_handoff", "artifact_whitespace_tokens_before_report_and_handoff"]}, indent=2))
