import hashlib
import json
from pathlib import Path
import re
import time

started = time.perf_counter()
out = Path(__file__).resolve().parent
root = out.parents[3]
packet = "lanes/k214-lean/source-completion-20261119/mp-command/"
dependency = "lanes/bb196-lean-build/pa196/"
pins = {}
bytes_read = 0
def read(path):
    global bytes_read
    raw = (root / path).read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    pins[path] = digest
    bytes_read += len(raw)
    return raw
handoff_bytes = read(packet + "handoff.json")
assert hashlib.sha256(handoff_bytes).hexdigest() == "428b84ded727c2ce987e548317e7cdc0a83f4c64219df948cb9d8073d2ca42e1"
handoff = json.loads(handoff_bytes)
modules = {}
for entry in handoff["moduleMap"]:
    raw = read(entry["path"])
    assert hashlib.sha256(raw).hexdigest() == entry["sha256"]
    modules[entry["module"].split(".")[-1]] = raw.decode()
for entry in handoff["documentation"] + handoff["readOnlyProjectDependencies"]:
    assert hashlib.sha256(read(entry["path"])).hexdigest() == entry["sha256"]
guard = read(handoff["guardModule"]["path"])
assert hashlib.sha256(guard).hexdigest() == handoff["guardModule"]["sha256"]
data = {
    "source": read("lanes/formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json"),
    "program": read("lanes/k214-lean/Source/Program.lean"),
}
assert hashlib.sha256(data["source"]).hexdigest() == "cb95a219e1f4fd9fbd620fd1667312ef31975c24457adf23a01c45fa86aee8bb"
assert data["program"] == read("lanes/champion-lean-build/project/Champion/K214/Source/Program.lean")
source = json.loads(data["source"])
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


# Independently parse the literal generic schemas. No producer checker is run.
def instruction(expression, base=0, register=0):
    tokens = re.findall(r"\.[A-Za-z]+|none|some|base|r|\d+|\+", expression)
    tag = tokens.pop(0)[1:]
    assert tag in {"inc", "dec", "jump"}
    def number():
        token = tokens.pop(0)
        value = base if token == "base" else register if token == "r" else int(token)
        if tokens and tokens[0] == "+":
            tokens.pop(0)
            value += int(tokens.pop(0))
        return value
    result = [tag]
    if tag != "jump":
        result.append(number())
    while tokens:
        option = tokens.pop(0)
        assert option in {"none", "some"}
        result.append(None if option == "none" else number())
    assert len(result) == {"inc": 3, "dec": 4, "jump": 2}[tag]
    return result

texts = {}
def dep(name):
    if name not in texts:
        texts[name] = read(dependency + name).decode()
    return texts[name]
def expected(name, count, base=0, register=0):
    text = dep(name)
    body = text[text.index("def expected"):]
    body = re.split(r"\n(?:def Bound|private theorem)", body, maxsplit=1)[0]
    cases = {key: instruction(value, base, register)
        for key, value in re.findall(r"^\s*\| (\d+|_) => ([^\r\n]+)", body, flags=re.MULTILINE)}
    return [cases[str(i)] if str(i) in cases else cases["_"] for i in range(count)]
unpair_text = dep("M6/Source/UnpairBinding.lean")
unpair_array = unpair_text.split("#[", 1)[1].split("]", 1)[0]
unpair = [instruction(line) for line in unpair_array.splitlines() if line.strip().startswith(".")]
assert len(unpair) == 14
push = expected("M6/Source/AXPushBinding.lean", 19)
def relocated(rows, offset):
    return [[row[0], *([row[1]] if row[0] != "jump" else []),
             *(None if x is None else x + offset for x in row[2 if row[0] != "jump" else 1:])]
            for row in rows]
def reader(rows, base, exit_port, renaming):
    result = []
    for row in rows:
        prefix = [row[0]] if row[0] == "jump" else [row[0], renaming[row[1]]]
        targets = row[1:] if row[0] == "jump" else row[2:]
        result.append(prefix + [exit_port if v is None else base + v - 3933 for v in targets])
    return result

boundaries = {}
phases = []
def consume(name, first, rows):
    for offset, row in enumerate(rows):
        pc = first + offset
        assert pc not in boundaries
        assert resolve(pc) == row, (name, pc, resolve(pc), row)
        boundaries[pc] = {"phase": name, "instruction": row}
    phases.append({"phase": name, "first": first, "last": first + len(rows) - 1, "rows": len(rows)})

mp_rename = [0, 1, 8, 3, 5, 4, 6, 7, 2]
assert all(mp_rename[mp_rename[i]] == i for i in range(9))
consume("field", 4244, reader(unpair, 4244, 4258, mp_rename))
consume("first push", 4258, relocated(push, 4233))
consume("first copy", 4277, expected("M6/Source/CopyToT.lean", 7, 4277, 4))
consume("partial pop", 4284, expected("M6/Source/UnpairPartialSteps.lean", 11, 4284))
consume("pair", 4295, relocated(push[6:16], 4264))
consume("multiply four", 4305, expected("M6/Source/AXTimes4.lean", 6, 4305))
guard_rows = []
for pc in range(4311, 4324):
    match = re.search(r"row_" + str(pc) + r" : resolveAt Program.sites " +
        str(pc) + r" = some \((.*?)\) := by", guard.decode())
    assert match
    guard_rows.append(instruction(match[1]))
consume("reviewed guard", 4311, guard_rows)
consume("success push", 4324, relocated(push, 4299))
consume("last copy", 4343, expected("M6/Source/CopyToT.lean", 7, 4343, 4))
consume("actual return", 4350, [["jump", 25]])
assert sorted(boundaries) == list(range(4244, 4351))

# Inspect the inherited fetch instructions actually consumed by MPFetch.
ax = read("lanes/k214-lean/Source/AXCommand.lean").decode()
assert ax == read("lanes/champion-lean-build/project/Champion/K214/Source/AXCommand.lean").decode()
prefix_body = ax.split("def fetchPrefixExpected", 1)[1].split("#[", 1)[1].split("]", 1)[0]
prefix = [instruction(piece) for piece in re.split(r",\s*(?=\.)", prefix_body) if piece.strip()]
assert len(prefix) == 9
consume("fetch prefix", 25, prefix)
fetch_rename = [0, 1, 8, 5, 4, 3, 6, 7, 2]
consume("fetch reader", 34, reader(unpair, 34, 48, fetch_rename))
consume("actual selector", 48, [["dec", 3, 4351, 49], ["dec", 3, 4244, 50]])
assert sorted(boundaries) == list(range(25, 50)) + list(range(4244, 4351))
assert "def target (a : Nat) : Nat := if a = 0 then 4351 else if a = 1 then 4244 else 50" in ax
assert "def seed (n l : Nat) : Nat := if l = 0 then n else l-1" in ax
assert "def nextN (n l : Nat) : Nat := if l = 0 then n+1 else n" in ax

for name, fragments in {
    "MPField": ["Readers.Bound Program.sites relocation", "⟨rename, by decide, 4244, 4258⟩",
                "Readers.unpair_add relocation bound"],
    "MPPush": ["AXPushParam.Bound Program.sites 4233", "AXPushParam.push bound"],
    "MPCopy": ["CopyToT.Bound Program.sites 4 4277", "CopyToT.Bound Program.sites 4 4343",
               "CopyToT.copy (by decide) (by decide) first_bound", "CopyToT.copy (by decide) (by decide) last_bound"],
    "MPCons": ["UnpairPartial.Bound Program.sites 4284", "AXPair.Bound Program.sites 4264",
               "AXTimes4.Bound Program.sites 4305", "AXCons.cons pop_bound pair_bound times_bound"],
    "MPSuccessPush": ["AXPushParam.Bound Program.sites 4299", "AXPushParam.push bound"],
    "MPCommand": ["resolveAt Program.sites 4350 = some (.jump (some 25))", "to_guard_result",
                  "by_cases hc :", "sp.append ss", "sp.append (return_to_root"],
    "MPFetch": ["fetch_command_steps n l s", "Dispatch.target 1 = 4244", "Cantor.decode_pair",
                "pf'.append pb", "mp_command_steps", "FetchDispatch.seed", "FetchDispatch.nextN"],
}.items():
    assert all(fragment in modules[name] for fragment in fragments), name

# Symbolic complete-register checks. Distinct symbols keep arbitrary data distinct.
frame = [f"F{i}" for i in range(9)]
def write_many(frame, changes):
    return [changes.get(i, frame[i]) for i in range(9)]
def mp(t, w, d, h, l, f):
    return write_many(f, {1:t,2:w,4:d,5:h,6:0,7:0,8:l})
def field(l, d, f):
    return write_many(f, {8:l,4:d,6:0,7:0})
def push_regs(t,w,x,y,f):
    return write_many(f, {1:t,2:w,6:x,7:y})
def unpair_regs(w,h,x,y,f):
    return write_many(f, {2:w,5:h,6:x,7:y})
def copy_regs(d,t,x,f):
    return write_many(f, {4:d,1:t,6:x})
def guard_regs(t,h,x,f):
    return write_many(f, {1:t,5:h,6:x})
def relocate_regs(f):
    return [f[mp_rename[i]] for i in range(9)]
target = mp("t","w","d","h","l",frame)
assert push_regs("t","w",0,0,mp(0,0,"d","h","l",frame)) == target
assert field("l","d",mp("t","w",0,"h",0,frame)) == target
assert copy_regs("d","t",0,mp(0,"w",0,"h","l",frame)) == target
assert guard_regs("t","h",0,mp(0,"w","d",0,"l",frame)) == target
assert relocate_regs(unpair_regs("l","d",0,0,relocate_regs(frame))) == field("l","d",frame)
command_frame = ["n",0,0,"a",0,0,0,0,0]
assert mp("t","w","d","h","l",command_frame) == ["n","t","w","a","d","h",0,0,"l"]

# Pin generic proof inputs and literal source semantics without replaying them.
for name in [
    "M6/Source/Syntax.lean", "M6/Source/Semantics.lean", "M6/Source/Determinism.lean",
    "M6/Source/PathTrie.lean", "M6/TreeSite.lean",
    "PA196/Source/Readers.lean", "M6/Source/UnpairRelocation.lean",
    "M6/Source/FetchUnpairTransport.lean", "M6/Source/SegmentTransfer.lean",
    "M6/Source/UnpairAddition.lean", "M6/Source/UnpairPartial.lean",
    "M6/Source/AXPushParamSteps.lean", "M6/Source/AXPushParam.lean",
    "M6/Source/AXPairSteps.lean", "M6/Source/AXPair.lean", "M6/Source/AXCons.lean",
    "M6/Source/AXCode.lean", "M6/Source/Cantor.lean",
    "PA196/Commands/Store.lean", "PA196/Commands/Code.lean",
]:
    dep(name)
manifest = json.loads(read("targets/champions-manifest.json"))
forbidden = {a["module"] for a in manifest["anchors"]} | {a["provider_module"] for a in manifest["anchors"]}
imports = {}
for name, text in modules.items():
    stripped = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    stripped = re.sub(r"--[^\n]*", "", stripped)
    assert re.match(r"\s*module\b", stripped)
    assert not re.search(r"\b(sorry|sorryAx|admit|unsafe|native_decide)\b|^\s*(?:public\s+|private\s+)?axiom\s|set_option\s+max", stripped, flags=re.MULTILINE)
    imports[name] = re.findall(r"^(?:public )?import\s+(\S+)", stripped, flags=re.MULTILINE)
    assert not set(imports[name]) & forbidden
anchors = [a for a in manifest["anchors"] if a["id"].startswith("K214_")]
for a in anchors:
    assert hashlib.sha256(read(a["path"])).hexdigest() == a["full_file_sha256"]
    assert a["state"] == "DRAFT_SORRY"
meaning = next(d for d in manifest["definitions"] if d["module"] == "Champion.K214.Meaning")
assert hashlib.sha256(read(meaning["path"])).hexdigest() == meaning["sha256"]
elapsed = time.perf_counter() - started
assert elapsed < 25
assert bytes_read < 3 * 1024 * 1024
report = {
    "status": "INDEPENDENT_STATIC_SOURCE_PASS_NOT_ELABORATION",
    "handoff_sha256": pins[packet + "handoff.json"],
    "module_count": len(modules), "program_leaf_count": len(flattened),
    "mp_rows": 107, "fetch_selector_rows": 25, "total_rows": len(boundaries),
    "phases": phases, "rows": boundaries,
    "symbolic_complete_register_identities": 6,
    "symbolic_register_coordinates": 54,
    "new_module_imports": imports,
    "new_module_placeholders_and_direct_draft_imports": 0,
    "frozen_k214_anchors_unchanged": [a["path"] for a in anchors],
    "input_pins": pins,
    "bytes_read": bytes_read, "source_check_seconds": elapsed,
    "trace_terms": 0, "proof_replay": 0, "lean_invocations": 0,
    "remote_actions_or_observations": 0, "sealed_exports": [],
    "scope": "Exact static source bindings and symbolic frame identities. The universal source audit is in independent-review.txt. No compiler/axiom or endpoint-completion claim."
}
(out / "independent-check.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
print(json.dumps({k: report[k] for k in ["status", "module_count", "program_leaf_count", "mp_rows",
    "fetch_selector_rows", "total_rows", "symbolic_complete_register_identities", "bytes_read",
    "source_check_seconds", "proof_replay", "lean_invocations", "remote_actions_or_observations"]}, indent=2))