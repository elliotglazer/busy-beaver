#!/usr/bin/env python3
"""Finite input checks for FusionController.tex, with no upstream code dependencies.

Run python -B -I -S check_controller.py alongside FusionController.tex.
An optional argument path/to/fusion compares its machine.tm and word.txt
files with that same appendix, or checks the six files alone if the paper
is absent. All inputs are read-only. CRLF is normalized to LF in memory.
"""

from collections import Counter, deque
from hashlib import sha256
from pathlib import Path
from sys import argv

if not __debug__:
    raise SystemExit("Use an interpreter with assertions enabled.")

# Case, working states, bootstrap clock, expected nonterminal sites,
# phases, extra L tests and ordered machine and word fingerprints.
CASES = [
    ("PA140", 140, 432506, 1928, 2833, 26,
     "1bdad618ca7826da18831bdc4023a4bfa11407c7c1fb709314b627044307ef03",
     "b19139955891808e127d6c9e7a7a1273642124525026eaa91b02c521d32fade0"),
    ("Z2_141", 141, 438470, 1984, 2915, 28,
     "55ee3df54adb4a70a3b874c393595f1f0b12872a240e32724587e6a541104c07",
     "ddb701138458ca9cc12709625cbde69bc72c5f6f3cf5e82e29925ef2b4bf6c7f"),
    ("ZF145", 145, 436482, 2285, 3356, 34,
     "41f8eae81a134c240661aacaffb3490ffb9ffcd77ac7f16da99614482dff1534",
     "55b4303ec31e5aef73da3d2d7e9437955efdc32c018d5f24866f8b2b6d5cb049"),
]
SLOTS = "OTRBCLSW"
WINDOW = f"{2**40-1-342:040b}1000101011"


def read_machine(data, n):
    table = {}
    for i, line in enumerate(data.decode("ascii").splitlines(keepends=True)):
        q, bit = divmod(i, 2)
        _, _, raw_w, direction, raw_next = line.split()
        w, dest = int(raw_w), int(raw_next)
        assert line == f"{q} {bit} {w} {direction} {dest}\n"
        assert w in (0, 1) and direction in ("R", "L") and 0 <= dest <= n
        table[q, bit] = (w, 1 if direction == "R" else -1, dest)
        assert (dest == n) == ((q, bit) == (44, 0))
    assert len(table) == 2*n and table[44, 0] == (0, -1, n)
    return table


def boot(table, steps):
    # Coordinates translated so the initial head is at 49.
    ones = set()
    q, head = 0, 49
    for _ in range(steps):
        w, dx, q = table[q, int(head in ones)]
        (ones.add if w else ones.discard)(head)
        head += dx
    left = "1"*444 + "00" + "".join("1"*(x+1)+"0" for x in (0,0,9,0,31,0,49))
    goal = {j for j, c in enumerate(left[::-1] + WINDOW + "001", -len(left)) if c == "1"}
    assert (q, head, ones) == (127, 39, goal)
    assert len(ones) == 581


def local(table):
    for q in [*range(7, 25), 47]:
        assert table[q, 1] == (1, -1, q)
    for q in (6, 25, 26):
        assert table[q, 1] == (1, 1, q)
    for q in range(7, 25):
        assert table[q, 0] == (0, -1, {7:47, 16:3}.get(q, q-1))
    # Source state, left-to-right bits, starting index, moves, result.
    tiles = [
        (3, "01", 1, 3, 6, "01", 2),
        (3, "11", 1, 7, 5, "10", 2),
        (3, "001", 0, 4, 25, "010", 2),
        (47, "0", 0, 1, 2, "1", -1),
        (2, "11", 0, 1, 47, "01", -1),
        (2, "001", 1, 2, 5, "010", 3),
        (5, "01", 1, 5, 5, "10", 2),
        (5, "001", 1, 4, 5, "010", 3),
        (5, "0001", 1, 4, 25, "0011", 3),
        (6, "01", 0, 3, 6, "01", 1),
        (6, "00", 0, 2, 26, "00", 2),
        (25, "01", 0, 2, 25, "01", 2),
        (25, "001", 0, 9, 25, "001", 3),
    ]
    for q, s, i, steps, target, result, final in tiles:
        tape = list(map(int, s))
        for _ in range(steps):
            assert 0 <= i < len(tape)
            tape[i], dx, q = table[q, tape[i]]
            i += dx
        assert (q, tape, i) == (target, list(map(int, result)), final)


def P(x, y):
    return (x+y)*(x+y+1)//2 + y


def parse(word):
    stack = []
    for ch in word:
        if ch in "ABCZ":
            stack.append(ch)
        elif ch == "+":
            stack.append(("+", stack.pop()))
        else:
            assert ch == "*"
            rhs = stack.pop()
            stack.append(("*", stack.pop(), rhs))
    term, = stack
    n, current = 0, term
    while current[0] == "+":
        outer = current[1]
        assert outer[0] == "*" and outer[1][0] == "*"
        n += 1
        current = outer[2]
    assert current[0] == "*"
    return term, n


def value(term, values):
    if isinstance(term, str):
        return values[term]
    if term[0] == "+":
        return 1 + value(term[1], values)
    return 2 * P(value(term[2], values), value(term[1], values))


def rows_check(n, words):
    assert len(words) == 8 and "C" in words[-1]
    terms, premises = zip(*map(parse, words))
    results = [value(t, dict(A=a, B=0, C=41-a, Z=0))
               for a in range(9, -1, -1) for t in terms]
    assert results[-1] >= 41 and results[-2] > 0
    assert P(6, P(2, 0)) == 48
    header = 2 * P(31, 0) + 1
    assert header == 993
    items = [header, *results[:-2]]
    shifted = [x+1 for x in items[::-1]] + [6]
    assert len(shifted) == 80 and 2 not in shifted
    assert min(results[:-2]) == 1732986632043
    assert tuple(premises) == {
        140:(2,0,0,0,1,0,0,1), 141:(0,0,0,0,0,1,2,1), 145:(0,0,0,0,0,1,1,2)
    }[n]
    assert sum(map(len, words)) == {140:133, 141:139, 145:165}[n]
    assert results[-2] == {
        140:1366859975744968410652371116, 141:8813841726141, 145:8875385371731
    }[n]
    print("  row lengths", tuple(map(len, words)), "premises", premises)
    print("  letters", sum(map(len, words)), "minimum retained output", min(results[:-2]),
          "minimum with header", min(items), "cache", results[-2],
          "cache bits", results[-2].bit_length())


def listing(words):
    # Fall-through assembly. Integer labels are resolved immediately.
    # String labels allow forward references. No jumps cost instructions.
    program, labels = [], {}

    def mark(name):
        assert name not in labels
        labels[name] = len(program)

    def emit(op, yes=None, no=None):
        assert op[1] in SLOTS and (op[0] == "-") == (no is not None)
        program.append((op, yes if yes is not None else len(program)+1, no))

    def transfer(donor, targets, out=None):
        loop = len(program)
        assert donor not in targets
        zero = loop+1+len(targets) if out is None else out
        emit("-"+donor, loop if not targets else None, zero)
        for i, dst in enumerate(targets):
            emit("+"+dst, loop if i+1 == len(targets) else None)

    def split(src):
        j = len(program)
        emit("-"+src, no=j+6)
        emit("-L", no=j+3)
        emit("+O", j)
        transfer("O", "L")
        emit("+L", j)
        assert len(program) == j+6
        transfer("O", src)

    def pack(targets, out=None):
        j = len(program)
        emit("+T")
        emit("-L", no=j+3)
        emit("+O", j)
        transfer("T", "L")
        emit("-L", j+1, j+6)
        assert len(program) == j+6
        transfer("O", targets, out)

    def postfix(word):
        for ch in word:
            if ch == "+":
                emit("+T")
            elif ch == "*":
                split("S")
                pack("TT")
            else:
                transfer("S", "L")
                pack("S")
                if ch != "Z":
                    r = {"A":"R", "B":"B", "C":"C"}[ch]
                    transfer(r, "LT")
                    transfer("L", r)

    mark("fetch")
    split("W")
    transfer("L", "R")
    split("W")
    transfer("L", "B")
    emit("-R", no="observe")
    mark("select")
    emit("-R", no="compare")
    postfix("Z")
    mark("entry")
    postfix("C*+")
    mark("block")
    emit("+C")
    postfix("".join(words))
    emit("-R", "block", "compare")
    mark("compare")
    postfix("B*")
    mark("cache")
    emit("-C", no="empty")
    emit("-T", "cache", "final")
    mark("empty")
    transfer("B", "TT")
    emit("-T", "cache", "final")
    mark("final")
    transfer("B", "T")
    emit("-C", "select", "observe")
    mark("observe")
    emit("-C", no="clear")
    emit("-C", no="clear")
    emit("-C", "clear", "stop")
    mark("clear")
    transfer("C", "")
    split("S")
    transfer("L", "C")
    emit("-S", no="reset")
    emit("+O")
    transfer("O", "S", "fetch")
    mark("reset")
    transfer("T", "")
    mark("again")
    emit("+T")
    emit("-C", no="done")
    emit("+W", "again")
    mark("done")
    pack("S", "fetch")
    mark("stop")
    code = [(op, labels.get(y, y), labels.get(n, n)) for op, y, n in program]
    return code, labels["entry"]


def closure(table, n, words):
    code, start = listing(words)
    end = len(code)
    def successors(pc, may):
        op, yes, zero = code[pc]
        r = op[1]
        if op[0] == "+":
            yield yes, may | {r}, 25
        else:
            if r in may:
                yield yes, may, 25
            yield zero, may - {r}, 26

    # Treat W as possibly positive from launch, even before installation.
    seed = frozenset("RCSW")
    allowed = {start:seed}
    work = [start]
    while work:
        pc = work.pop()
        if pc == end:
            continue
        for m, after, _ in successors(pc, allowed[pc]):
            if m not in allowed or not after <= allowed[m]:
                allowed[m] = allowed.get(m, frozenset()) | after
                work.append(m)
    assert set(allowed) == set(range(end+1))
    assert code[0][0] == "-W" and set("SW") <= allowed[0]
    phases = deque([(start, seed, 127, 39, bytes(map(int, WINDOW)))])
    seen, skips, widths, gatecounts, returns = {}, Counter(), [], [], Counter()
    halted = 0
    while phases:
        pc, may, q, i, incoming = phases.popleft()
        assert may <= allowed[pc]
        t, dummy = 0, 0
        x = bytearray(incoming)
        while q != n:
            if i == -1:
                assert x[0] == 1 and (8 <= q <= 15 or 17 <= q <= 24)
                actual = "+" + SLOTS[q-8] if q < 16 else "-" + SLOTS[q-17]
                if pc != end and actual == code[pc][0]:
                    if pc in seen:
                        assert seen[pc] == bytes(x)
                    else:
                        seen[pc] = bytes(x)
                        for nxt, bound, ret in successors(pc, allowed[pc]):
                            returns[ret] += 1
                            phases.append((nxt, bound, ret, 0, seen[pc]))
                    break
                assert 17 <= q <= 23 and actual[1] not in may
                skips[actual[1]] += 1
                dummy += 1
                q, i = 26, 0
            assert 0 <= i < 50 and t < 1000
            x[i], dx, q = table[q, x[i]]
            i += dx
            t += 1
        else:
            assert pc == end
            halted += 1
        assert t > 0
        widths.append(t)
        gatecounts.append(dummy)
    assert halted == 1 and set(seen) == set(range(end))
    assert returns[25] == end and returns[26] == sum(op[0]=="-" for op, _, _ in code)
    assert max(widths) == 351 and max(gatecounts) == 2
    assert start == 32 and len(set(seen.values())) == {140:1744, 141:1794, 145:2065}[n]
    print("  sites", end, "entry", start, "fetch", 0, "phases", len(widths),
          "max moves", max(widths), "returns", dict(returns))
    print("  distinct windows", len(set(seen.values())), "max extra tests", max(gatecounts),
          "extra tests", dict(sorted(skips.items())))
    return end, len(widths), skips


def appendix_inputs(paper, size):
    # Decode the standalone hexadecimal representation to canonical text.
    title = r"\subsection*{" + str(size) + " working states}"
    assert paper.count(title) == 1
    block = paper.split(title)[1].split(r"\begin{verbatim}", 1)[1].split(r"\end{verbatim}", 1)[0]
    printed, packed = block.strip().split("\n\n")
    assert len(packed.split()) == size
    transitions = []
    for q, pair in enumerate(packed.split()):
        assert len(pair) == 6 and all(c in "0123456789abcdef" for c in pair)
        for bit in (0, 1):
            entry = int(pair[3*bit:3*bit+3], 16)
            w = entry & 1
            direction = "R" if entry & 2 else "L"
            dst = entry // 4
            transitions.append(f"{q} {bit} {w} {direction} {dst}\n")
    return "".join(transitions).encode("ascii"), (printed+"\n").encode("ascii")


def main(root):
    source = Path(__file__).with_name("FusionController.tex")
    paper = source.read_text(encoding="utf-8") if source.exists() else None
    if root is None and paper is None:
        raise SystemExit("Supply FusionController.tex beside the checker or a Fusion path.")
    for case, n, clock, sites, phases, extra, hm, hw in CASES:
        if root is None:
            raw, data = appendix_inputs(paper, n)
        else:
            folder = root/"machines"/case
            raw = (folder/"machine.tm").read_bytes().replace(b"\r\n", b"\n")
            data = (folder/"word.txt").read_bytes().replace(b"\r\n", b"\n")
            if paper is not None:
                assert appendix_inputs(paper, n) == (raw, data)
        assert sha256(raw).hexdigest() == hm and sha256(data).hexdigest() == hw
        table = read_machine(raw, n)
        words = data.decode("ascii").splitlines()
        assert data == ("\n".join(words)+"\n").encode("ascii")
        print(case, "states", n, "clock", clock)
        local(table)
        boot(table, clock)
        rows_check(n, words)
        assert closure(table, n, words) == (sites, phases, Counter(L=extra, O=3, C=2))
    print("All three finite input checks passed.")
    print("Manuscript appendix", "verified." if paper is not None else "not supplied.")
    print("Transition and word files", "verified." if root is not None else "not supplied.")


if __name__ == "__main__":
    if len(argv) > 2:
        raise SystemExit("Usage: python -B -I -S check_controller.py [path/to/fusion]")
    main(Path(argv[1]) if len(argv) == 2 else None)
