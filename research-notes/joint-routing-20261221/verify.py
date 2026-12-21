#!/usr/bin/env python3
"""Independent finite replay for JointRouting.tex. Use python -I -S -B verify.py.
No dependencies, network requests, solver or search code. The table and word
are checked independently of the decoder construction. All files use LF.
"""
from collections import Counter, deque
from hashlib import sha256
from pathlib import Path
from sys import argv

if not __debug__:
    raise SystemExit("Use an interpreter with assertions enabled.")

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
            assert 0 <= i < 50 and t < 3000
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
    assert max(widths) <= 3000
    assert start == 32
    print("  sites", end, "entry", start, "fetch", 0, "phases", len(widths),
          "max moves", max(widths), "returns", dict(returns))
    print("  distinct windows", len(set(seen.values())), "max extra tests", max(gatecounts),
          "extra tests", dict(sorted(skips.items())))
    return end, len(widths), skips, len(set(seen.values())), max(widths), max(gatecounts)



def precise(table, n, words):
    # Replay each distinct phase as integer-state transitions, retaining exact
    # positivity masks. A simultaneous S debit may clear S at W installation.
    from functools import cache
    code,start = listing(words)
    end = len(code)
    def bit(r):
        return 1<<SLOTS.index(r)
    calls = Counter()
    @cache
    def path(q,pos,bits,pc):
        events=extra=excluded=0
        while q != n:
            if pos == -1:
                assert bits&1 and (8<=q<=15 or 17<=q<=24)
                action = "+"+SLOTS[q-8] if q<16 else "-"+SLOTS[q-17]
                if pc != end and code[pc][0]==action:
                    break
                assert action[0]=="-" and action[1] in "OCL"
                excluded |= bit(action[1])
                extra += 1
                q,pos = 26,0
            assert 0<=pos<50 and events<3000
            current = (bits>>pos)&1
            w,dx,q = table[q,current]
            bits ^= (w^current)<<pos
            pos += dx
            events += 1
        else:
            assert pc == end
            calls["halt"] += 1
        assert events>0
        calls["phases"] += 1
        calls["longest"] = max(calls["longest"],events)
        calls["extra"] = max(calls["extra"],extra)
        return bits,excluded
    work=[(127,39,int(WINDOW[::-1],2),start,sum(bit(r) for r in "RCSW"))]
    seen={}
    while work:
        q,pos,bits,pc,mask=work.pop()
        b,excluded=path(q,pos,bits,pc)
        assert mask&excluded == 0
        if pc==end:
            continue
        item=(pc,b)
        if (seen.get(item,0)>>mask)&1:
            continue
        seen[item] = seen.get(item,0) | (1<<mask)
        op,yes,no=code[pc]
        tag=bit(op[1])
        if op[0]=="+":
            work.append((25,0,b,yes,mask|tag))
        elif mask&tag:
            work.append((25,0,b,yes,mask))
            work.append((25,0,b,yes,mask&~tag))
            if pc==0 and mask&bit("S"):
                assert op=="-W"
                work.append((25,0,b,yes,mask&~(tag|bit("S"))))
        else:
            work.append((26,0,b,no,mask))
    assert set(pc for pc,_ in seen)==set(range(end))
    count=sum(m.bit_count() for m in seen.values())
    print("  mask tuples",count,"issued site/window pairs",len(seen),dict(calls))
    return count, calls

def sefa_rows():
    # Independent transcription of the thirteen displayed equations of Scaled.
    # Expressions are constructed as postfix words from their outer operations.
    def I(x,y): return x+y+"*"
    def E(x,y): return I(x,y)+"+"
    def ap(f,x): return I(x,f)
    def S(x): return ap("Z+",x)
    def G(x): return ap("Z++",x)
    def B(x): return ap("Z+++",x)
    def F(x,y): return ap("Z",E(y,x))
    def D(x,y,z): return ap("Z",S(E(y,E(x,z))))
    def T(x): return I(x,"Z")
    def C(x,y): return I(y+"+",x)
    a,b,c="ABC"
    def L(x): return ap(c,x)
    J,H,h=E(c,"Z"), E("Z",c+"+"), ap(I("Z",c+"+"),"Z")
    return [
        I(L(h),D(L("Z"),L(S(h)),L(b))),
        E(I(c,b),I(ap(a,c),ap(a,b))),
        I(F(S(a),b),S(F(a,b))),
        I(b,D(a,a,b)),
        E(I(c,b),E(I(c,a),I(b,a))),
        I(ap(T(a),E(b,"Z")),b),
        E(I(c,a),I(E(b,a),ap(H,b))),
        I(ap(T(c),E(b,S(a))),L(E(b,a))),
        I(B(S(G(a))),G(S(a))),
        I(F(ap(T(J),b),L(b)),ap(J,b)),
        I(ap(C(c,a),b),L(ap(a,b))),
        I(B(S(a)),S(F(B(a),B(a)))),
        I(ap(E(a,c),b),E(ap(a,b),L(b))),
    ]

def z_rows():
    # Direct postfix emission from the fifteen Z axioms.
    a, b, c, z = "ABCZ"
    one, left, right, iota = "Z+", "Z++", "Z++Z*", "Z+Z*"
    def I(x, y): return x + y + "*"
    def E(x, y): return I(x, y) + "+"
    def P(x, y): return E(y, x)
    def N(x): return I(x, z)
    def apply(f, x): return I(x, f)
    def D(x, y): return apply(one, P(x, y))
    def M(x, y): return apply(iota, P(x, y))
    def H(x): return N(E(x, z))
    w, v = N(I(a, c)), N(E(a, c))
    S = N(N(I(c, b)))
    Q = E(z, c)
    gate = D(M(a, apply(left, c)), D(M(b, apply(right, c)), P(a, b)))
    case = D(D(M(v, a), M(v, c)), a)
    k = a + "+"
    return [
        I(M(gate, H(c)), z),
        I(apply(right, P(a, b)), b),
        I(H(P(iota, iota)), iota),
        I(D(z, c), c),
        E(I(c, b), I(apply(E(c, z), a), P(a, b))),
        I(D(D(M(a, b), apply(c, a)), one), M(a, S)),
        I(D(apply(c, P(a, b)), apply(Q, a)), z),
        I(D(a, apply(c, a)), D(a, apply(c, z))),
        E(I(b, a), I(apply(c, b), apply(c, a))),
        E(I(c, b), E(I(c, a), I(b, a))),
        I(M(case, H(c)), z),
        I(apply(left, P(a, b)), a),
        I(apply(Q, a), apply(c, P(a, w))),
        I(apply(I(k, c), b), apply(c, apply(k, b))),
        I(apply(E(a, c), b), P(apply(c, b), apply(a, b))),
    ]


# The 93 retained pairs in increasing state order from Gutin's NF130
# template. A triple is hex(4*target + 2*[right] + write). The ports
# (117,0), (63,1), (61,1), (120,1) and sometimes (40,0) are rewired.
FIXED = """
09b058 0070b9 0130bc 06a011 01a016 082015 00e01b 0bc01d 01c021 020025
024029 02802d 02c031 030035 034039 03803d 00c041 040045 044049 04804d
04c051 050055 054059 05805d 05c061 072067 06f06b 06f064 074067 07a07d
076077 0b4071 07f009 037062 039044 035044 1ce1f5 08c001 02309b 08f095
1e01dd 088091 0840cd 0590b0 20809d 066105 0ac054 0090bd 0f4005 025050
0c7034 0c812e 032109 0d8024 0590e5 048171 096048 0e0001 0880d5 03d044
0e8085 0a81a7 1100a5 1d8141 0cc0f1 1041fd 12f024 108044 10c0f3 170101
176059 0a004c 0d3058 0c405b 0c0131 1f81c5 1f90dc 09c060 0ec1c9 1701cd
1b8030 04d1d5 0fc04c 1c015f 0900dd 0e81e5 1e81ec 1d01ed 0bb113 0070c5
1e1201 2041f1 1bc1d1
""".split()


def connect(text, words, n):
    tags, tree, *numbers = text.split()
    assert tags == "".join(f"{i}.0," for i in range(len(words)))
    assert tree.replace("(","").replace(")","") == "".join(words)
    depth = 0
    for token in tree:
        if token == "(":
            depth += 1
        elif token == ")":
            assert depth > 0
            depth -= 1
    assert depth == 0 and tree.count("(") == sum(map(len, words))-1
    cost, entry, head, reset, compare, *wires = map(int, numbers)
    assert cost == n - 93 == len(wires)//2 + (compare < 0)
    assert len(wires) % 2 == 0 and n >= 130
    reusable = sorted(set(range(70,111)) - {75,76,92,93})
    keep = sorted(set(range(130))-set(reusable))
    labels = [69,69,61,60,62,52] + reusable + list(range(130,n))
    t = {}
    for q,packed in zip(keep,FIXED,strict=True):
        for bit, tri in enumerate((packed[:3],packed[3:])):
            dest,flags = divmod(int(tri,16),4)
            t[q,bit] = (flags&1, 1 if flags&2 else -1, n if dest == 130 else dest)
    for i,x in enumerate(wires):
        q,b = labels[6+i//2],i%2
        assert abs(x)<6+len(wires)//2
        if b and x==5:
            t[q,b] = 0,-1,9
        else:
            t[q,b] = b,1 if x<0 else -1,labels[abs(x)]
    t[117,0] = 0,-1,labels[entry]
    t[63,1] = 1,-1,labels[head]
    t[61,1] = 1,1,labels[reset]
    if compare >= 0:
        t[120,1] = 1,1,labels[compare]
    else:
        last = labels[-1]
        t[40,0] = 0,-1,last
        t[last,0] = 0,-1,120
        t[last,1] = 1,-1,69
        t[120,1] = 1,-1,62
    return t


PROOFS = {
    "Z191": (191,432506,z_rows,326,238,11154,10709711128536,
             3984,5845,78,3592,
             "de20ddb7a3e20158d333336b5a184c5cdbcfd8aab775762e3da559f1da5916f8",
             "35cd9c22ace2bf55cd915eec8595de3b92c3bc91ed7f7539794a56d9653505c2"),
    "SEFA180": (180,433500,sefa_rows,238,28,1385,23733932849941405763900,
             2998,4398,58,2707,
             "2c49b37abfb87b8892cf2535ee6279f00634e6ed99912a908d35dfbb324b8a83",
             "4aa0930fe8c118d927fd5c4303f92d21cd53217a50f4b6f1c4fcaaa535b9989d")
}


def test(root, case):
    (n,steps,formula,size,small,bits,cache,sites,count,extras,windows,hm,hw) = PROOFS[case]
    machine = (root/(case+".tm")).read_bytes().replace(b"\r\n",b"\n")
    word = (root/(case+".word")).read_bytes().replace(b"\r\n",b"\n")
    assert sha256(word).hexdigest()==hw and sha256(machine).hexdigest()==hm
    words = word.decode("ascii").splitlines()
    assert words==formula() and sum(map(len,words))==size and "C" in words[-1]
    print(case, n, "working states at cut", steps, "steps")
    table = read_machine(machine,n)
    local(table)
    boot(table,steps)
    reached = {0}
    for _ in range(n):
        reached.update(dst for (q,bit),(_,_,dst) in table.items() if q in reached)
    assert reached==set(range(n+1))
    terms, premises = zip(*map(parse, words))
    print("  premises",premises)
    results = [value(t,dict(A=a,B=0,C=41-a,Z=0)) for a in range(9,-1,-1) for t in terms]
    assert max(results).bit_length()==bits and min(results[:-2]) == small
    assert results[-2:]==[cache,35253431255044]
    assert results[-1]>=41 and P(6,P(2,0))==48
    header = 2*P(31,0)+1
    shifted = [x+1 for x in reversed([header]+results[:-2])] + [6]
    assert header==993 and len(shifted)==10*len(words) and 2 not in shifted
    print("  cache",cache,"bits",bits,"minimum",small,"safe observations",len(shifted))
    merged = closure(table,n,words)
    assert merged==(sites,count,Counter(L=extras,O=3,C=2),windows,351,2)
    visits, stats = precise(table,n,words)
    assert stats["longest"]==351 and stats["extra"]==2 and stats["halt"]==1
    assert (visits,stats["phases"])=={"SEFA180":(202816,4106),"Z191":(270272,5452)}[case]
    layout = (root/(case+".layout")).read_text(encoding="ascii")
    assert connect(layout,words,n)==table
    print("  signed layout and physical replay agree")


if __name__=="__main__":
    for case in PROOFS:
        test(Path(__file__).resolve().parent,case)
    print("All finite tests passed.")
