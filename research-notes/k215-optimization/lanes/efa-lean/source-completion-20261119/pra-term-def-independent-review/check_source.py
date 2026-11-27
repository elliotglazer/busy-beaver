from __future__ import annotations
import hashlib, json, re, time
from pathlib import Path

started = time.perf_counter()
out = Path(__file__).resolve().parent
root = out.parents[3]
project = root / "lanes/champion-lean-build/project"
producer = root / "lanes/pra-lean/source-completion-20261119/positive-instance/function-term/recursion/term-def"
recursion = producer.parent
functions = recursion.parent
positive = functions.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
relative = lambda p: p.relative_to(root).as_posix()
pins = {}
def pin(path, digest=None):
    actual = sha(path)
    if digest is not None:
        assert actual == digest, (relative(path), actual, digest)
    pins[relative(path)] = actual
    return actual

handoff_path = producer / "handoff.json"
pin(handoff_path, "a0e88fd761edd60e820f5ef02ed7e6773688508c8ddaf328374fc99ff06cdb5d")
handoff = json.loads(handoff_path.read_text(encoding="utf-8-sig"))
for name, digest in handoff["files"].items():
    pin(producer / name, digest)
for name, digest in json.loads((producer / "input-pins.json").read_text(encoding="utf-8-sig")).items():
    pin(root / name, digest)
stage = root / "review/champion-source-components-stage4-accepted-20261119.json"
pin(stage, "adbe238b65cc88ca1c46d1c17f250bd2cd995eb4d40d7c6a7c8a467b00ff0593")
manifest_path = root / "targets/champions-manifest.json"
pin(manifest_path, "9cb6ce8dffcf673e0842b420b2fc26008c9722c945e9196e1cb5a2efeefc2bf7")
manifest = json.loads(manifest_path.read_text(encoding="utf-8-sig"))
for a in manifest["anchors"]:
    assert a["state"] == "DRAFT_SORRY" and a["proof_status"] == "FROZEN_UNPROVED"
    pin(root / a["path"], a["full_file_sha256"])
for d in manifest["definitions"]:
    pin(root / d["path"], d["sha256"])
bb_manifest_path = root / "targets/manifest.json"
pin(bb_manifest_path)
bb = json.loads(bb_manifest_path.read_text(encoding="utf-8-sig"))
for a in bb["anchors"]:
    assert a["state"] == "SEALED" and a["proof_status"] == "PROVED"
    pin(root / a["path"], a["sealed_sha256"])
assert len(bb["anchors"]) == 3

module_suffix = "Champion/PRA243/Proof/EquationCompiler/"
overlay = {}
for directory, names in [
    (producer, ["TermRecursionInstances", "DefiningEquationInstances"]),
    (recursion, ["RecursionEquations", "ParameterFreeRecursion"]),
    (functions, ["FunctionCodes", "TermCompilation"]),
    (positive, ["HornEquality", "PackedTuples"]),
]:
    for name in names:
        overlay["Champion.PRA243.Proof.EquationCompiler." + name] = directory / (module_suffix + name + ".lean")
new = {name: path for name, path in overlay.items() if path.is_relative_to(producer)}

def source_code(path):
    text = path.read_text(encoding="utf-8-sig")
    # Read-only source parsing, never execution or proof replay.
    text = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", "", text)
banned = {a["module"] for a in manifest["anchors"]} | {a["provider_module"] for a in manifest["anchors"]}
todo = list(new.items())
closure, external = {}, set()
while todo:
    name, path = todo.pop()
    if name in closure:
        continue
    text = source_code(path)
    assert not re.search(r"\b(sorry|sorryAx|admit|unsafe|native_decide)\b|^\s*(?:private\s+|public\s+)?axiom\s", text, re.MULTILINE), name
    imports = re.findall(r"^(?:public )?import\s+(\S+)", text, re.MULTILINE)
    assert not set(imports) & banned, name
    closure[name] = {"path": relative(path), "sha256": pin(path), "imports": imports}
    for dependency in imports:
        if dependency.startswith("Champion."):
            dep_path = overlay.get(dependency, project / (dependency.replace(".", "/") + ".lean"))
            assert dep_path.is_file(), dependency
            todo.append((dependency, dep_path))
        else:
            external.add(dependency)
claimed = json.loads((producer / "source-check.json").read_text(encoding="utf-8-sig"))
assert closure == claimed["champion_import_closure"]
assert len(closure) == 10

def normalized(s):
    return " ".join(s.split())
rows, declarations = [], []
for module, path in new.items():
    text = source_code(path)
    assert "set_option autoImplicit false" in text
    assert not re.search(r"\b(Classical\.choice|noncomputable|Nonempty\.some|axiom|unsafe)\b", text)
    for match in re.finditer(r"^(def|theorem)\s+(\w+)", text, re.MULTILINE):
        name = match.group(2)
        declarations.append(name)
        cursor = match.end()
        while cursor < len(text):
            while text[cursor].isspace():
                cursor += 1
            if text[cursor] not in "({":
                assert text[cursor] == ":", (name, text[cursor:cursor+40])
                break
            opening = text[cursor]
            stack, end = [opening], cursor + 1
            while stack:
                char = text[end]
                if char in "({[":
                    stack.append(char)
                elif char in ")}]":
                    assert {"(":")", "{":"}", "[":"]"}[stack.pop()] == char
                end += 1
            content = text[cursor+1:end-1]
            names, typ = content.split(":", 1)
            typ = normalized(typ)
            for binder in names.split():
                implicit = opening == "{"
                classification = "TYPING" if implicit and typ == "Nat" else "SOURCE"
                proof = "StandardPRA.DefiningEquation" in typ
                rows.append({
                    "module": module, "declaration": name, "binder": binder,
                    "type": typ, "implicit": implicit, "classification": classification,
                    "source_role": "frozen DefiningEquation certificate" if proof else ("arity formation" if classification == "TYPING" else "arbitrary source data"),
                    "source": "frozen Meaning.lean:18-43,102-116; independent-review.txt sections2-6",
                    "expanded_proof_type": "Prop: exactly zero/proj/comp/recZero/recSucc; output remains Nonempty in Prop" if proof else None,
                })
            cursor = end
producer_audit = json.loads((producer / "binder-audit.json").read_text(encoding="utf-8-sig"))
def key(row):
    return (row["module"], row["declaration"], row["binder"], normalized(row["type"]), row["implicit"])
assert [key(r) for r in rows] == [key(r) for r in producer_audit["rows"]]
for reviewed, original in zip(rows, producer_audit["rows"]):
    expected_bin = "TYPING" if original["classification"] == "TYPING" else "SOURCE"
    assert reviewed["classification"] == expected_bin
counts = {name: sum(r["classification"] == name for r in rows) for name in ["SOURCE", "STANDING", "TYPING", "RULED", "EXCESS"]}
assert counts == {"SOURCE":37,"STANDING":0,"TYPING":22,"RULED":0,"EXCESS":0}
assert len(rows) == 59 and len(declarations) == 15

def declaration(text, name):
    match = re.search(r"^(?:def|theorem)\s+" + name + r"\b", text, re.MULTILINE)
    assert match
    rest = text[match.start():]
    after = re.search(r"\n(?:def|theorem)\s+", rest)
    return rest[:after.start()] if after else rest
term_text = source_code(overlay["Champion.PRA243.Proof.EquationCompiler.TermRecursionInstances"])
def_text = source_code(overlay["Champion.PRA243.Proof.EquationCompiler.DefiningEquationInstances"])
for name in ["recursionZeroInstance", "recursionSuccInstance"]:
    text = declaration(term_text, name)
    assert "| zero" in text and "| succ n" in text
    header = text.split(":= by", 1)[0]
    assert header.count("Derivation") == 1
    assert "StandardPRA.DefiningEquation" not in header
assembly = declaration(def_text, "definingEquationInstance")
assert "Nonempty (Derivation" in assembly and "cases d with" in assembly
for case, consumer in [("zero","zeroInstance"),("proj","projectionInstance"),
                       ("comp","compositionInstance"),("recZero","recursionZeroInstance"),
                       ("recSucc","recursionSuccInstance")]:
    assert "| " + case in assembly and consumer in assembly
assert "termFinCaseEta sigma" in assembly
assert "sigma fzero" in assembly and "sigma i.succ" in assembly
assert "termSubstIdentity" in declaration(def_text, "definingEquationInContext")
assert "termSubstVariables" in declaration(def_text, "closedDefiningEquation")
assert "Fin.elim0 i : Fin 1" in declaration(def_text, "closedDefiningEquation")
elapsed = time.perf_counter() - started
assert elapsed < 25
assert sum(p.stat().st_size for p in out.iterdir() if p.is_file()) < 3*1024*1024
(out / "checked-pins.json").write_text(json.dumps(pins, indent=2)+"\n", encoding="utf-8")
(out / "binder-audit.json").write_text(json.dumps({
    "verdict":"SOURCE_REVIEW_PASS_PENDING_LEAN", "counts":counts,
    "producer_detail":{"SOURCE_DATA":34,"SOURCE_PROOF":3,"TYPING":22},
    "rows":rows}, indent=2)+"\n", encoding="utf-8")
result = {
    "verdict":"SOURCE_REVIEW_PASS_PENDING_LEAN",
    "static_status":"STATIC_PIN_IMPORT_BINDER_CHECK_PASS_NOT_ELABORATION",
    "elapsed_seconds":elapsed,"producer_handoff_sha256":sha(handoff_path),
    "new_modules":{name:closure[name] for name in new},
    "champion_import_closure":closure,"external_frontier":sorted(external),
    "checked_pin_count":len(pins),"new_declarations":len(declarations),
    "binder_rows":len(rows),"binder_counts":counts,
    "proof_case_coverage":["zero","proj","comp","recZero","recSucc"],
    "source_review_findings":[],"producer_executed":False,"proof_or_machine_replay":False,
    "builds":0,"remote_actions":0,"generated_terms":0,"producer_edits":0,
    "DRAFT_ANCHORS":8,"PRA_DRAFT_ANCHORS":3,"BB196_SEALED_UNCHANGED":3,
    "UNREGISTERED_SORRIES":{"found":0,"scope":"listed ten-module source closure; textual only"},
    "DRAFT_IMPORT_VIOLATIONS":{"found":0,"scope":"same closure"},"SEALED_THIS_TURN":0,
}
(out / "independent-check.json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
print(json.dumps({"verdict":result["verdict"],"seconds":elapsed,"pins":len(pins),
    "closure":len(closure),"binder_counts":counts,"declarations":len(declarations)}))
