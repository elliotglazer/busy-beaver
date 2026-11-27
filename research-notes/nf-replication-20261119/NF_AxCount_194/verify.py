"""Reconstruct the complete 194-state table, compare the Lean literals, and run the physical decoder tests."""
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "checks"))
from physical import check

TABLE = "b09780339627978563272865b52090922f0e93394a5e0f1fb8ecb5a0ee903144"
PARENT = "18ec8262ccf9a52101ea2152c40b30c97eab8fa1a259d3396d6c9719bf4b8662"
SOURCE = "8061150fe59d1e478c2a61fafc3e5c3759abe02f4eca10a4c76f7553eb6000da"

OLDSOURCE = "ccfe427de701a5ced94c231c6203ccc19dde0e7682c25ecfaf1502e9b2fadac5"

LAYOUT = "0d4dcdd6e7b1a261570ef5fa5aa454c7926a1cc5a9540c9879b910700e53c2ee"
REDIRECTS = "cd1f1d9edcb3066ff7e0834322a2d8c0f7e650748794fb02598ada45023b2923"

def require(condition, message):
    if not condition:
        raise ValueError(message)

def pinned(path, expected):
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == expected, "SHA-256 mismatch for " + path.name)
    return data

def register_program(sites):
    intervals = {}
    for i, (path, op, operand) in enumerate(sites):
        for j in range(len(path)+1):
            prefix = path[:j]
            lo, _ = intervals.get(prefix, (i,i))
            intervals[prefix] = (lo,i+1)
    n = len(sites)
    program = []
    for i, (path, op, operand) in enumerate(sites):
        def branch(bit, count):
            matches = [k for k in range(len(path)-1,-1,-1) if path[k] == bit]
            lo, hi = intervals[path[:matches[count-1]]]
            return lo if bit == "1" else hi % n
        if op == "CI":
            instruction = (op, operand, ((i+1) % n,))
        elif op == "CD":
            instruction = (op, operand, (branch("0",1), (i+1) % n))
        else:
            instruction = ("jump", None, (branch("0" if op == "CB" else "1",operand),))
        program.append(instruction)
    return program

def local_block(program, start, stop):
    body = []
    for op, operand, successors in program[start:stop]:
        require(all(start <= x <= stop for x in successors), "Nonlocal macro exit")
        body.append((op, operand, tuple(x-start for x in successors)))
    return body

def transitions(lines):
    arcs = {}
    for line in lines:
        if line and not line.startswith("#"):
            q,b,w,m,z = line.split()
            require((q,int(b)) not in arcs, "Duplicate transition")
            arcs[q,int(b)] = (w,m,z)
    return arcs

def main():
    if not __debug__:
        raise RuntimeError("Run with normal Python, because the physical decoder tests use assertions.")
    candidate = ROOT / "candidate.tm"
    reference = ROOT / "reference" / "counting196.tm"
    source = ROOT / "source.sites.json"
    original = pinned(reference, PARENT).decode().splitlines()
    signed = json.loads(pinned(source, SOURCE))
    raw = pinned(candidate, TABLE)
    old_sites = json.loads(pinned(ROOT / "reference/counting196.sites.json", OLDSOURCE))
    require(len(old_sites) == len(signed) == 3443, "Unexpected source size")
    prior_graph = register_program(old_sites)
    present_graph = register_program(signed)
    require(prior_graph[:40] == present_graph[:40] and prior_graph[3321:] == present_graph[3321:],
            "Outer control changed")
    # The endpoints delimit all ten emitted rows in the 196-state release.
    endpoints = [40,400,724,1253,1436,1720,2093,2360,2645,3036,3321]
    next_pc = 40
    for row in [0,1,2,9,7,8,4,5,6,3]:
        lo, hi = endpoints[row:row+2]
        end = next_pc + hi-lo
        require(local_block(prior_graph,lo,hi) == local_block(present_graph,next_pc,end),
                "Changed register code in row " + str(row))
        next_pc = end
    require(next_pc==3321, "Incomplete batch")
    layout = transitions(pinned(ROOT / "reference/layout196.tm", LAYOUT).decode().splitlines())
    require(len(layout)==392, "Wrong 196-state layout")
    changes = json.loads(pinned(ROOT / "reference/redirects.json", REDIRECTS))
    for q,b,w,d,t,ww,dd,tt in changes:
        require(layout[q,b] == (w,d,t), "Incorrect starting transition")
        layout[q,b] = (ww,dd,tt)
    reachable = set()
    pending = ["k:64"]
    while pending:
        state = pending.pop()
        if state in reachable or state == "halt":
            continue
        reachable.add(state)
        pending.extend(layout[state,b][2] for b in (0,1))
    actual = transitions(raw.decode().splitlines())
    require({k:v for k,v in layout.items() if k[0] in reachable} == actual,
            "Reachable transitions disagree with the published table")
    header = (ROOT / "lean/src/Table194.lean").read_text()
    dec = json.JSONDecoder()
    labels, _ = dec.raw_decode("[" + header.split("def stateNames : Array String := #[",1)[1])
    literals, _ = dec.raw_decode(header.split("def literalRows : List String := ",1)[1])
    start = int(re.search(r"def start : State := (\d+)",header)[1])
    require(len(labels) == len(set(labels)) == 194, "Invalid state count")
    require(raw == ("#! start "+labels[start]+"\n"+"".join(literals)).encode(), "Lean literal mismatch")
    body = header[header.index("def instructionPair"):header.index("def machine")]
    pairs = re.findall(r"⟨(true|false), \.(left|right), (none|some \(\d+ : State\))⟩",body)
    require(len(pairs) == len(literals) == 388, "Incomplete transition function")
    literalset = set(literals)
    require(len(literalset)==388,"Duplicate transition")
    for i,(bit,where,target) in enumerate(pairs):
        dest = "halt" if target == "none" else labels[int(re.search(r"\d+",target)[0])]
        expected = f"{labels[i//2]} {i%2} {int(bit=='true')} {'L' if where=='left' else 'R'} {dest}\n"
        require(expected in literalset, "Wrong literal at transition "+str(i))
    data = (ROOT / "lean/src/P194MachineSourceData.lean").read_text()
    block = data.split("def packedSites : Array Nat := #[",1)[1].split("]",1)[0]
    words = [int(w,16) for w in re.findall(r"0x[0-9a-f]+",block)]
    ops = {"CI":0,"CD":1,"CB":2,"CC":3}
    require(len(signed)==3443 and len(words)==(len(signed)+15)//16,"Incorrect source length")
    for i,(path,op,reg) in enumerate(signed):
        val = (int("1"+path,2)<<6) | (reg<<2) | ops[op]
        require((words[i//16]>>(64*(i%16))) % (1<<64) == val, "Wrong source instruction "+str(i))
    cnt, rightmost = check(source,candidate,ROOT / "reference/NF192.tm",max(len(p) for p,_,_ in signed)+14)
    require(cnt=={'arithmetic': 7143, 'shifted': 71, 'break': 67, 'continue': 995} and rightmost==39, "Unexpected decoder coverage")
    print("Verified 194 states, 388 transitions, the literal register source, and the decoder tests.")
if __name__ == "__main__":
    main()
