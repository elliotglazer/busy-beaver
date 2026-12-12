"""Independent physical check against the revised source. Python 3, standard library only."""
from bisect import bisect_left
from collections import Counter, deque
import hashlib
import json
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Use Python without -O")
root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent
sha = lambda data: hashlib.sha256(data).hexdigest()
data = (root / "machine.tm").read_bytes()
sites = (root / "source.sites.json").read_bytes()
assert sha(data) == "7e1a2ea040568b56a77a43bac73dafb892dff79fbfa5c3a2422b7a0a644a9e1b"
assert sha(sites) == "3996f21bd7b1d3fd7dda2285e1e0d7603ba245b3237ba86990be620b3f93a7ab"
S = json.loads(sites)
edits = {int(k): d for k, d in json.loads((root / "edits.json").read_bytes()).items()}
old = {240: 428, 241: 478, 242: 480, 243: 362, 244: 356, 245: 266, 246: 488, 247: 64,
       248: 412, 250: 496, 252: 416, 253: 502, 254: 428, 255: 494, 256: 504, 257: 510,
       259: 370, 260: 516, 261: 507, 262: 520, 263: 64, 264: 484, 265: 526, 266: 420,
       268: 532, 269: 347, 271: 538}
assert set(edits) == set(old) - {240, 241}
T = {}
parent = dict(old)
for line in data.decode("ascii").splitlines():
    sq, sb, sw, dr, sr = line.split()
    q, b, w, r = map(int, (sq, sb, sw, sr))
    assert (q, b) not in T and w in (0, 1) and dr in ("L", "R") and 0 <= r <= 169
    T[q, b] = w, (1 if dr == "R" else -1), r
    u = 2 * (q + (q >= 120)) + b
    val = 4 * (r + (r >= 120)) + 2 * w + (dr == "R")
    if u in edits:
        assert val == edits[u] != old[u]
    else:
        parent[u] = val
assert set(T) == {divmod(u, 2) for u in range(338)}
prior = "".join(f"{u//2} {u%2} {parent[u]//2%2} {'LR'[parent[u]%2]} {parent[u]//4}\n" for u in range(340))
assert sha(prior.encode()) == "d6d410ddbe5e8f9c286a2c3f98792aaf5e4587b9aee7127f0a8528f3733488bd"
todo, seen = [0], set()
while todo:
    q = todo.pop()
    if q not in seen and q != 169:
        seen.add(q)
        todo.extend(T[q, b][2] for b in (0, 1))
assert seen == set(range(169))

# Every unconditional arithmetic row, including both variable padding scans.
engine = [10, 6, 19, 4, 117, 18, 25, 21, 29, 22, 13, 27, 115, 10]
for q in range(8, 28):
    engine.extend([4 * ({8: 1, 18: 3}.get(q, q-1)), 4*q+2])
for u, v in enumerate(engine, 2):
    assert parent[u] == v and u not in edits
assert len(engine) == 54 and parent[57] == 115 and parent[59] == 119
order = [4, 3, 7, 6, 0, 2, 8, 5, 1]
selector = {base+i: (op, r) for i, r in enumerate(order) for base, op in ((9, "I"), (19, "D"))}

# Build the instruction graph by binary prefix order. A subtree's successor
# starts just beyond its maximal leaf, with wraparound at the last leaf.
P = [x[0] for x in S]
assert len(P) == 2532 and P == sorted(set(P)) and max(map(len, P)) == 42
assert all(p and not set(p)-{"0", "1"} for p in P)
assert not any(q.startswith(p) for p, q in zip(P, P[1:]))
assert sum(1 << (42-len(p)) for p in P) == 1 << 42

def left(prefix):
    i = bisect_left(P, prefix)
    assert i < len(P) and P[i].startswith(prefix)
    return i

def past(prefix):
    return bisect_left(P, prefix+"2") % len(P)

def cut(prefix, bit, n):
    for _ in range(n):
        assert bit in prefix
        prefix = prefix.rsplit(bit, 1)[0]
    return prefix

ops, arcs = [], []
for i, (p, name, r) in enumerate(S):
    assert 0 <= r < 9
    if name == "CI": op, dst = "I", (past(p),)
    elif name in ("IC2", "IC3"): op, dst = "I", (left(cut(p, "1", int(name[2])-1)),)
    elif name == "CD": op, dst = "D", (past(p), None if p[-1]=="1" else past(p[:-1]))
    elif name == "CL": op, dst = "D", (i, past(p))
    elif name == "CC": op, dst = "J", (left(cut(p, "1", r)),)
    elif name == "CB": op, dst = "J", (past(cut(p, "0", r)),)
    else:
        assert name == "HALT"
        op, dst = "H", ()
    ops.append((op, r))
    arcs.append(dst)

def skip(pc):
    walked = set()
    while pc is not None and ops[pc][0] == "J":
        assert pc not in walked
        walked.add(pc)
        pc = arcs[pc][0]
    return pc

assert all(skip(i) is not None for i in range(len(S)))
arith = {i for i, (op, _) in enumerate(ops) if op in ("I", "D")}
assert len(arith) == 2277
comparator = set(range(2513, 2519))
assert {j for i, row in enumerate(arcs) if i not in comparator for j in row if j in comparator} == {2513}
assert [tuple(skip(j) for j in arcs[i]) for i in range(2513, 2517)] == [(2514,2519),(2515,2519),(2516,2519),(2519,2518)]
assert ops[2513:2517] == [("D",4)]*4 and ops[2518][0] == "H"
assert ops[2519] == ("D",4) and arcs[2519] == (2519,2520)

def bits(i):
    x = [1]*43 + [0,1,1,1,1,1,0,0]
    for j, b in enumerate(P[i]):
        x[42-j] = int(b == "0")
    return bytes(x)

# Compare the exact startup with the original move by move and with the
# register contents obtained after the finite logical prefix.
pc, regs = 0, [0,1,0,0,0,0,0,0,0]
prefix_ops = 0
for _ in range(114):
    op, r = ops[pc]
    b = 0
    if op == "I":
        regs[r] += 1
    if op == "D":
        b = int(regs[r] == 0)
        regs[r] -= 1-b
    prefix_ops += op in "ID"
    pc = arcs[pc][b]
assert (pc, regs, prefix_ops) == (3, [0,0,0,2,0,0,0,2,0], 103)
ones, boot = set(), set()
q = h = 0
for _ in range(64169):
    b = int(h in ones)
    boot.add((q, b))
    assert 2*(q+(q>=120))+b not in edits
    w, d, q = T[q, b]
    if w: ones.add(h)
    else: ones.discard(h)
    h += d
assert (q, h, len(ones)) == (167, -7, 192)
expected = {h-42+i for i,v in enumerate(bits(3)) if v}
expected.update(range(h-175, h-42))
cursor = h-178
for r in order:
    expected.update(range(cursor-regs[r], cursor+1))
    cursor -= regs[r]+2
assert ones == expected


# A sound lower approximation to the set of guaranteed-zero registers at
# each program point. Both successors are checked at every ordinary issue.
zeros = {3: frozenset()}
todo = [3]
while todo:
    i = todo.pop()
    op, r = ops[i]
    for b, j in enumerate(arcs[i]):
        if j is None:
            continue
        z = zeros[i]
        if op == "D" and r in z and not b:
            continue
        if op in "ID":
            z = z | {r} if b else z - {r}
        if j not in zeros or not zeros[j] <= z:
            zeros[j] = zeros.get(j, z) & z
            todo.append(j)
assert {3,7} <= zeros[2513]

# Each window is a byte string with one byte per physical bit.
# Unknown exterior cells may only be crossed at a proved engine gate.
requests = Counter()
touched = set()
def segment(q, h, word, stops):
    cells = bytearray(word)
    for step in range(4096):
        if q == 169:
            return "halt", bytes(cells), step
        if h == -1:
            assert q in selector and cells[0] == 1
            # The two shortest remaining margins occur only at LEFT.
            assert cells[1] == 1 or selector[q][1] == 3
            requests[cells[1]] += 1
            return selector[q], bytes(cells), step
        if q == 167 and h == 42:
            for i, val in stops.items():
                if cells == val:
                    return i, val, step
        assert 0 <= h < 51
        key = q, cells[h]
        touched.add(key)
        cells[h], d, q = T[key]
        h += d
    raise AssertionError("controller loop or excessive duration")

# Compare the complete behavior for CACHE=0,1,2,3 and a symbolic tail.
comparisons = []
for value in range(5):
    rem = value
    q, h, word = 167, 42, bits(2513)
    log = []
    for _ in range(20):
        gate, word, _ = segment(q, h, word, {2519: bits(2519), 2520: bits(2520)})
        if gate == "halt":
            assert value == 3
            break
        if gate in (2519, 2520):
            assert value != 3 and (gate == 2519 or (value < 4 and rem == 0))
            break
        op, r = gate
        assert op == "D"
        if r == 4:
            assert value < 4 or rem > 0
            zero = rem == 0
            rem = max(0, rem-1)
            log.append("0" if zero else "+")
        else:
            assert r in zeros[2513]
            zero = True
            log.append(f"R{r}=0")
        q, h = 28+zero, 0
    else:
        raise AssertionError("unresolved comparator")
    comparisons.append([str(value) if value < 4 else ">=4", log, gate])
assert [v[-1] for v in comparisons] == [2519,2519,2519,"halt",2519]

# Relate physical arithmetic calls to normalized source vertices.
# Track an offset of +1 only until its matching decrement. No temporary
# register change survives a source issue or comparator entrance.
pending = deque([(3, 167, 42, bits(3), frozenset())])
issued, pcs = set(), set()
counts = Counter()
total = longest = 0
while pending:
    dest, q, h, word, post = pending.popleft()
    pc = skip(dest)
    assert pc in arith
    known = zeros.get(pc, frozenset()) | post
    credit = None
    duration = 0
    counts["phases"] += 1
    for _ in range(100):
        gate, word, steps = segment(q, h, word, {2513: bits(2513)} if pc == 2513 else {})
        total += steps
        duration += steps
        if gate == 2513:
            assert pc == 2513 and credit is None
            if counts["comparisons"] == 0:
                pending.append((2519, 167, 42, bits(2519), frozenset()))
            counts["comparisons"] += 1
            break
        assert gate != "halt"
        op, r = gate
        if credit is None and gate == ops[pc]:
            assert pc not in comparator
            pcs.add(pc)
            counts["issues"] += 1
            if (pc, word) not in issued:
                assert len(issued) < 10000
                issued.add((pc, word))
                for b, j in enumerate(arcs[pc]):
                    assert j is not None
                    z = zeros.get(pc, frozenset())
                    pending.append((j, 28+b, 0, word, z | {r} if b else z - {r}))
            break
        if op == "I":
            assert credit is None
            credit = r
            q = 28
            counts["auxiliary_increment"] += 1
        elif r == credit:
            credit = None
            q = 28
            counts["cancel"] += 1
        else:
            assert op == "D" and r in known
            q = 29
            counts["zero_test"] += 1
        h = 0
    else:
        raise AssertionError("unbounded auxiliary actions")
    longest = max(longest, duration)
assert pcs == arith - comparator
assert len(issued) == len(pcs) == 2273
assert counts == dict(phases=3298, comparisons=2, issues=3296, auxiliary_increment=42, cancel=42, zero_test=42)
print(json.dumps(dict(machine_sha256=sha(data), source_sha256=sha(sites), states=len(seen),
                      rows=len(T), reconstructed_parent=sha(prior.encode()), edits=len(edits),
                      engine_rows=56, boot_steps=64169, startup_rows=len(boot), startup_ones=len(ones),
                      source_sites=len(S), max_depth=max(map(len, P)), arithmetic_vertices=len(arith),
                      covered_ordinary_vertices=len(pcs), counts=counts, controller_steps=total,
                      longest_controller_phase=longest, all_gate_words_odd=True,
                      gate_low_bits_01=requests[0], gate_low_bits_11=requests[1],
                      tests=comparisons), indent=2))
