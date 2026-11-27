import hashlib
import json
from pathlib import Path
import re
import time

start = time.perf_counter()
out = Path(__file__).resolve().parent
root = out.parents[3]
paths = {
    "helper": "lanes/k214-lean/source-completion-20261119/MPGuard.lean",
    "proof": "lanes/k214-lean/source-completion-20261119/proof.txt",
    "handoff": "lanes/k214-lean/source-completion-20261119/handoff.json",
    "source": "lanes/formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json",
    "program": "lanes/k214-lean/Source/Program.lean",
    "project_program": "lanes/champion-lean-build/project/Champion/K214/Source/Program.lean",
    "syntax": "lanes/bb196-lean-build/pa196/M6/Source/Syntax.lean",
    "semantics": "lanes/bb196-lean-build/pa196/M6/Source/Semantics.lean",
    "determinism": "lanes/bb196-lean-build/pa196/M6/Source/Determinism.lean",
    "path_trie": "lanes/bb196-lean-build/pa196/M6/Source/PathTrie.lean",
    "tree_site": "lanes/bb196-lean-build/pa196/M6/TreeSite.lean",
    "refinement": "lanes/k214-lean/mp-source-refinement.txt",
    "manifest": "targets/champions-manifest.json",
}
data = {k: (root / p).read_bytes() for k, p in paths.items()}
hashes = {k: hashlib.sha256(v).hexdigest() for k, v in data.items()}
assert hashes["helper"] == "30609af936e2e632332762004cbb980bfa93cf854dc81186513633f5c0a73624"
assert hashes["source"] == "cb95a219e1f4fd9fbd620fd1667312ef31975c24457adf23a01c45fa86aee8bb"
assert hashes["program"] == hashes["project_program"] == "260290b7d67b98b8cf738c3a935c78af1c973d841e74ef56510f619ce63f4643"
source = json.loads(data["source"])
# Parse the finite Tree definitions directly. Do not execute the producer checker.
trees = {}
tags = {".inc": "CI", ".dec": "CD", ".breakTo": "CB", ".continueTo": "CC", ".halt": "CH"}
for name, body in re.findall(r"^def (node\d+) : Tree := (.+)$", data["program"].decode(), re.MULTILINE):
    tokens = re.findall(r"node\d+|\.[A-Za-z]+|\d+|[()]", body)
    position = [0]
    def term():
        token = tokens[position[0]]
        position[0] += 1
        if token == "(":
            value = term()
            assert tokens[position[0]] == ")"
            position[0] += 1
            return value
        if token == ".node":
            return ("branch", term(), term())
        if token == ".leaf":
            return ("leaf", term())
        if token in tags:
            if token == ".halt":
                return ("CH", 0)
            value = int(tokens[position[0]])
            position[0] += 1
            return (tags[token], value)
        return trees[token]
    trees[name] = term()
    assert position[0] == len(tokens)
trie_name = re.search(r"^def trie : Tree := (node\d+)$", data["program"].decode(), re.MULTILINE)[1]
flattened = []
todo = [("", trees[trie_name])]
while todo:
    prefix, tree = todo.pop()
    if tree[0] == "leaf":
        flattened.append([prefix, *tree[1]])
    else:
        todo.append((prefix + "1", tree[2]))
        todo.append((prefix + "0", tree[1]))
assert flattened == [[p, op, 0 if op == "CH" else arg] for p, op, arg in source]
assert len(flattened) == 4363

# Direct counterpart of incrementRev/successor and cutRev/cut, preserving failure.
def increment_rev(bits):
    if not bits:
        return None
    if bits[0] == "0":
        return "1" + bits[1:]
    tail = increment_rev(bits[1:])
    return None if tail is None else "0" + tail
def successor(path):
    result = increment_rev(path[::-1])
    return None if result is None else result[::-1]
def cut_rev(bit, count, path):
    if count == 0:
        return path
    if not path:
        return None
    return cut_rev(bit, count - (path[0] == bit), path[1:])
def cut(path, bit, count):
    result = cut_rev(bit, count, path[::-1])
    assert result is not None
    return result[::-1]
def locate(path):
    for i, (leaf, _, _) in enumerate(source):
        if leaf.startswith(path) or (path.startswith(leaf) and all(c == "0" for c in path[len(leaf):])):
            return i
    raise AssertionError("Unresolved target")
def after(path):
    target = successor(path)
    return None if target is None else locate(target)
def resolve(i):
    path, op, r = source[i]
    if op == "CI":
        return ["inc", r, after(path)]
    if op == "CD":
        return ["dec", r, after(cut(path, "0", 1)), after(path)]
    if op == "CB":
        return ["jump", after(cut(path, "0", r))]
    if op == "CC":
        return ["jump", locate(cut(path, "1", r))]
    return ["halt"]

expected = {
    4311: ["dec", 1, 4314, 4312], 4312: ["inc", 6, 4313],
    4313: ["jump", 4311], 4314: ["dec", 5, 4318, 4315],
    4315: ["dec", 6, 4317, 4316], 4316: ["jump", 4314],
    4317: ["jump", 4319], 4318: ["dec", 6, 4324, 4319],
    4319: ["dec", 5, 4321, 4320], 4320: ["jump", 4319],
    4321: ["dec", 6, 4323, 4322], 4322: ["jump", 4319],
    4323: ["jump", 4350],
}
helper = data["helper"].decode()
for pc, instruction in expected.items():
    assert resolve(pc) == instruction
    match = re.search(r"private theorem row_" + str(pc) +
        r" : resolveAt Program.sites " + str(pc) + r" = some \(\.(dec|inc|jump) (.*?)\) := by", helper)
    assert match
    assert [match[1], *map(int, re.findall(r"\d+", match[2]))] == instruction
targets = set()
writes = set()
for row in expected.values():
    if row[0] in ("dec", "inc"):
        writes.add(row[1])
        targets.update(row[2:])
    else:
        targets.add(row[1])
assert writes == {1, 5, 6}
assert targets - set(expected) == {4324, 4350}
code = re.sub(r"/-.*?-/", "", helper, flags=re.DOTALL)
code = re.sub(r"--[^\n]*", "", code)
assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b|set_option\s+max", code)
assert re.findall(r"^public import (\S+)", code, re.MULTILINE) == [
    "M6.Source.Determinism", "Champion.K214.Source.Program"]
assert re.search(r"theorem guard \(t h : Nat\) \(f : Registers\)", code)
manifest = json.loads(data["manifest"])
checked_anchors = []
for a in manifest["anchors"]:
    if a["id"].startswith("K214_"):
        assert hashlib.sha256((root / a["path"]).read_bytes()).hexdigest() == a["full_file_sha256"]
        assert a["state"] == "DRAFT_SORRY"
        checked_anchors.append(a["path"])
meaning = next(d for d in manifest["definitions"] if d["module"] == "Champion.K214.Meaning")
assert hashlib.sha256((root / meaning["path"]).read_bytes()).hexdigest() == meaning["sha256"]
result = {
    "status": "INDEPENDENT_SOURCE_CHECK_PASS_NOT_COMPILED",
    "input_pins": {paths[k]: v for k, v in hashes.items()},
    "program_rows_compared": len(flattened),
    "guard_rows_resolved": expected,
    "written_register_indices": sorted(writes),
    "preserved_register_indices": [0, 2, 3, 4, 7, 8],
    "only_external_exit_indices": sorted(targets - set(expected)),
    "frozen_k214_anchors_unchanged": checked_anchors,
    "helper_placeholders_or_prohibited_constructs": 0,
    "direct_draft_or_provider_imports": 0,
    "runtime_tests_or_replay": 0,
    "lean_invocations": 0,
    "remote_actions_or_observations": 0,
    "source_check_seconds": time.perf_counter() - start,
    "output_scope": "Literal source rows, declaration shape and text checks only. Universal operational reasoning is in independent-review.txt; no Lean elaboration or axiom closure inferred."
}
(out / "independent-source-check.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
print(json.dumps({k: v for k, v in result.items() if k not in {"input_pins", "guard_rows_resolved"}}, indent=2))