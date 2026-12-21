#!/usr/bin/env python3
"""Read-only finite replay of SEFA178. Requires Python 3.10+.
Use python -B -I -S check_sefa178.py [--candidate] [folder]
Without --candidate, every input file must have the specified SEFA178 hash.
With --candidate, accept other Fusion layouts for this exact word and cut.
The latter mode does not certify source history or arbitrary search metadata.
"""
import json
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


def boot(table, steps, observer=None):
    # Coordinates translated so the initial head is at 49.
    ones = set()
    q, head = 0, 49
    for _ in range(steps):
        if observer:
            observer(q,head,ones.__contains__)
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


def closure(table, n, words, observer=None):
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
        if observer:
            observer(-1,0,None)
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
            if observer:
                observer(q,i,x.__getitem__)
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
    return end, len(widths), skips, len(set(seen.values())), max(widths), max(gatecounts), widths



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

def displayed_rows():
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


# Binary input IDs, calculated after normalizing CRLF to LF.
PRIOR = {
    "machine.tm":"c8669c0ba927eaa5c3bdff6e9db90924578e5a8737103e6ccdb5926d2e4ff062",
    "word.txt":"4aa0930fe8c118d927fd5c4303f92d21cd53217a50f4b6f1c4fcaaa535b9989d",
    "selected.layout":"8fce82639b4d200dcb53e4c46cf0183698a46ca4f95c8c13544e339751d0afb4",
    "replay.json":"095a477aa13c4dffb2339f39b1f2386d987fd04acb5026b3e2a2f5bf7c0170a4",
}

PIN = dict(PRIOR, **{
    "machine.tm":"21e7111d092d6f505f6871a4ac620e866e0b423b8dd2e6a2558f4214d810ec39",
    "selected.layout":"cfea2d3f1dc487298bcf276abae988b715f782f4e9630d9cbee0319fabc95d30",
    "replay.json":"7ef67b50697d5812c913ae92dc73628c8e3a990760fe52b91dd985a74c2c10eb",
})

# Gutin, wlad-svennik/notes 149f332fb84dfb1ba59ae2cac7aed308d2e6c690,
# fusion/engine/template130.tm, packed per state as two 3-digit hex numbers.
# Each half is four times the destination plus 2 for R and the written bit.
TEMPLATE = """
09b058 0070b9 0130bc 06a011 01a016 082015 00e01b 0bc01d 01c021 020025
024029 02802d 02c031 030035 034039 03803d 00c041 040045 044049 04804d
04c051 050055 054059 05805d 05c061 072067 06f06b 06f064 074067 07a07d
076077 0b4071 07f009 037062 039044 035044 1ce1f5 08c001 02309b 08f095
1e01dd 088091 0840cd 0590b0 20809d 066105 0ac054 0090bd 0f4005 025050
0c7034 0c812e 032109 0d8024 0590e5 048171 096048 0e0001 0880d5 03d044
0e8085 0a81a7 1100a5 1d8141 0cc0f1 1041fd 12f024 108044 10c0f3 170101
0f80f5 13c119 13811f 184197 120125 176059 0a004c 1140f9 1b2115 118123
0d013d 168197 13412b 148149 14c119 150145 154139 158135 15c0f9 0f0125
18e141 15a169 0d3058 0c405b 14416d 178165 13417d 0d0183 148185 188181
18c11d 190161 194129 198121 19c0f1 0f81a1 16c115 1241a9 1ac119 1b01a5
1841b5 0c0131 1f81c5 1f90dc 09c060 0ec1c9 1701cd 1b8030 04d1d5 0fc04c
1c015f 0900dd 0e81e5 1e81ec 1d01ed 0bb113 0070c5 1e1201 2041f1 1bc1d1
"""


def encode(table):
    return "".join(f"{q} {b} {w} {'R' if dx==1 else 'L'} {target}\n"
                   for (q,b),(w,dx,target) in sorted(table.items())).encode("ascii")


def template():
    t = {}
    for q, block in enumerate(TEMPLATE.split()):
        assert len(block)==6
        for i in (0,1):
            u=int(block[3*i:3*i+3],16)
            t[q,i]=u&1, (1 if u&2 else -1), u//4
    raw=encode(t)
    assert sha256(raw).hexdigest()=="e940213094bc0a60429cc3e965d118ac7a3dfc78afa2c1d3894c4de59af09584"
    assert read_machine(raw,130)==t
    return t


def parse_tree(text):
    # The first printed child corresponds to bit 1.
    letters="ABCZ*+"
    def parse_at(i):
        if text[i] in letters:
            return letters.index(text[i]), i+1
        assert text[i]=="("
        one, i=parse_at(i+1)
        zero,i=parse_at(i)
        assert text[i]==")"
        return (zero,one),i+1
    result,i=parse_at(0)
    assert i==len(text)
    return result


def decoder(tree, edges, entry, head, reset, compare):
    # Address histories below are read from right to left on the actual tape.
    def turn(q,prefix,bit):
        s=prefix+str(bit)
        i=len(prefix)
        for _ in range(80):
            if i==len(s):
                return q
            assert 0<=i<len(s)
            b=int(s[i])
            if q==2 and b==1:
                q,i=reset,i-1
            else:
                assert q>=6
                r=edges[q,b]
                q=abs(r)
                i+=1 if r>=0 else -1
        raise AssertionError("decoder failed to consume one address bit")

    def walk(q,prefix,t):
        if isinstance(t,int):
            assert q==t
            return 1
        assert q>=6
        return sum(walk(turn(q,prefix,b),prefix+str(b),child)
                   for b,child in enumerate(t))

    assert walk(entry,"10010",parse_tree(tree))==238
    assert walk(head,"10101",parse_tree("(Z(C(*+)))"))==4
    assert turn(reset,"000",0)==4
    assert turn(turn(reset,"",1),"1",1)==3

    if compare >= 0:
        for word,accept in [(73,{(8,4)}), (201,{(8,1)}),
                            (241,{(6,1),(7,4),(7,2),(8,3)})]:
            bits=f"{word:08b}"[::-1]
            q=compare
            for j in range(5,8):
                q=turn(q,bits[:j],bits[j])
                if (j+1,q) in accept:
                    break
            else:
                raise AssertionError(("comparison",word))


def materialize(raw,words):
    tag,tree,*args=raw.decode("ascii").split()
    assert tag=="".join(f"{i}.0," for i in range(13))
    assert tree.replace("(","").replace(")","")=="".join(words)
    cost,entry,head,reset,compare,*pairs=map(int,args)
    assert len(pairs)==2*(cost-int(compare<0))
    n=93+cost
    assert n>=130 and compare>=-1
    edges={(k//2,k%2):v for k,v in enumerate(pairs,12)}
    decoder(tree,edges,entry,head,reset,compare)
    labels=[69,69,61,60,62,52]
    labels += [q for q in range(70,111) if q not in (75,76,92,93)]
    labels += list(range(130,n))
    assert len(labels)==6+cost
    core=template()
    table={key:(w,dx,n if dst==130 else dst) for key,(w,dx,dst) in core.items()
           if key[0] not in labels[6:]}
    assert len(table)==2*93
    for (slot,b),v in edges.items():
        assert abs(v)<len(labels)-int(compare<0)
        if b==1 and v==5:
            action=(0,-1,9)
        else:
            action=(b,1 if v<0 else -1,labels[abs(v)])
        table[labels[slot],b]=action
    table[117,0]=0,-1,labels[entry]
    table[63,1]=1,-1,labels[head]
    table[61,1]=1,1,labels[reset]
    if compare>=0:
        table[120,1]=1,1,labels[compare]
    else:
        table[40,0]=0,-1,n-1
        table[n-1,0]=0,-1,120
        table[n-1,1]=1,-1,69
        table[120,1]=1,-1,62
    assert len(table)==2*n
    return table,labels,edges


def project(q):
    if q==164:
        return 87
    return q-int(q>164)


def recover179(raw,words,table,labels,edges):
    # Restore the original numbering, split 21, and undo the two redirects.
    assert [labels[j] for j in (21,22,39,59,68)]==[87,88,107,146,155]
    assert (edges[21,0],edges[21,1],edges[39,1],edges[59,1])==(20,-24,-12,-12)
    tag,tree,*args=raw.decode("ascii").split()
    assert list(map(int,args[:5]))==[85,90,59,16,68]
    special={(21,1):40,(77,0):20,(77,1):18,(78,1):77,
             (22,1):-77,(39,1):-77,(59,1):-77}
    def undo(u,b):
        if (u,b) in special:
            return special[u,b]
        v=edges[u-int(u>77),b]
        return v+int(v>=77)-int(v<=-77)
    parts=[tag,tree,"86","91","59","16","68"]
    parts.extend(str(undo(u,b)) for u in range(6,92) for b in (0,1))
    former=(" ".join(parts)+"\n").encode("ascii")
    assert sha256(former).hexdigest()==PRIOR["selected.layout"]
    old,oldlabs,_=materialize(former,words)
    assert oldlabs[77]==164 and sha256(encode(old)).hexdigest()==PRIOR["machine.tm"]
    changed=set()
    for (q,b),(w,dx,dst) in old.items():
        if table[project(q),b]!=(w,dx,project(dst)):
            changed.add((q,b))
    assert changed=={(q,1) for q in (87,107,146,164)}
    print("Recovered SEFA179 layout and table hashes. Four changed source rows after projection.")
    return old


def compare(old,table,words,widths):
    # Every regular transition commutes with project(). The exceptional
    # paths preserve each bit they touch and catch up at identical positions.
    hits=Counter()
    delay=[0]
    skipped=[]
    def observe(q,i,read):
        if skipped:
            assert skipped.pop()==(q,i)
            return
        if q not in (87,88,107,146,164) or not read(i):
            return
        x,y=int(read(i+1)),int(read(i+2))
        if q==88:
            assert not x or y
            return
        if q in (87,164):
            assert x==int(q==164)
            before,after=1,3
        else:
            assert y==0
            before,after=3,7
            skipped.extend([(84 if x else 86,i),(164,i+1)])
        def advance(tm,num):
            u,j=(q if tm is old else project(q)),i
            for _ in range(num):
                assert j>=i
                bit=int(read(j))
                w,dx,u=tm[u,bit]
                assert w==bit
                j+=dx
            assert j==i-1
            return u
        u=advance(old,before)
        assert project(u)==advance(table,after)
        hits[q,x]+=1
        delay[-1]+=after-before
    boot(old,433500,observe)
    assert hits==Counter({(146,1):497}) and delay==[1988] and not skipped
    print("Boot delays",delay[0],dict(hits))
    hits.clear()
    delay.clear()
    def phase(q,i,read):
        # Every phase begins in 127 or in 25/26 at the left edge. Detect
        # phase boundaries externally to avoid counting internal returns.
        if q==-1:
            assert not skipped
            delay.append(0)
        else:
            observe(q,i,read)
    ref=closure(old,179,words,phase)
    assert not skipped and len(delay)==len(widths)==len(ref[-1])
    assert widths==[a+b for a,b in zip(ref[-1],delay)]
    assert hits==Counter({(87,0):21,(164,1):47,(107,0):25,(107,1):15,
                          (146,0):125,(146,1):15})
    assert sum(delay)==856
    print("Phases",len(delay),"total extra moves",sum(delay),
          "moves before and after",sum(ref[-1]),sum(widths),"exceptional paths",dict(hits))


def regress(table,words):
    # Ignore all hashes and test representative wrong edits on exact masks.
    for key,replacement in [((87,1),(1,-1,108)), ((87,1),(1,-1,84)),
                            ((107,1),(1,1,87)), ((146,1),(1,1,87)),
                            ((155,1),(1,-1,61))]:
        altered=dict(table)
        assert altered[key]!=replacement
        altered[key]=replacement
        try:
            precise(altered,178,words)
        except AssertionError:
            print("Rejected",key,"->",replacement)
        else:
            raise AssertionError(("accepted altered transition",key))


def test(root,candidate=False):
    inputs={k:(root/k).read_bytes().replace(b"\r\n",b"\n") for k in PIN}
    ids={k:sha256(data).hexdigest() for k,data in inputs.items()}
    if not candidate:
        assert ids==PIN
    machine,word=inputs["machine.tm"],inputs["word.txt"]
    info=json.loads(inputs["replay.json"])
    steps=info["steps"] if candidate else 435488
    assert type(steps) is int and 0<steps<10000000
    assert sha256(word).hexdigest() == "4aa0930fe8c118d927fd5c4303f92d21cd53217a50f4b6f1c4fcaaa535b9989d"
    words = word.decode().splitlines()
    assert words == displayed_rows()
    print("Machine SHA-256", sha256(machine).hexdigest())
    assert len(words)==13 and sum(map(len,words))==238 and "C" in words[-1]
    terms, premises = zip(*map(parse, words))
    print("Premises by row",premises)
    results = [value(t,dict(A=a,B=0,C=41-a,Z=0)) for a in range(9,-1,-1) for t in terms]
    print("Minimum retained", min(results[:-2]), "maximum bits",max(results).bit_length(), "index of max",results.index(max(results))+1)
    print("Cache",results[-2],results[-2].bit_length(),"discard",results[-1],results[-1].bit_length())
    print("Row maxima", [max(results[i::13]).bit_length() for i in range(13)])
    print("Row minima bits",[min(results[i::13]).bit_length() for i in range(13)])
    table = read_machine(machine, len(machine.splitlines())//2)
    n=len(table)//2
    built,labels,edges=materialize(inputs["selected.layout"],words)
    assert table==built
    local(table)
    assert results.index(max(results))==117
    assert max(results).bit_length()==1385 and min(results[:-2]) == 28
    assert results[-2:]==[23733932849941405763900,35253431255044]
    assert results[-1]>=41 and P(6,P(2,0))==48
    header = 2 * P(31,0) + 1
    shifted = [x+1 for x in reversed([header]+results[:-2])] + [6]
    assert header==993 and len(shifted)==130 and 2 not in shifted
    print("  header",header,"safe post-comparison observations",len(shifted))
    reached = {0}
    for _ in range(len(table)//2):
        reached.update(dst for (q,bit),(_,_,dst) in table.items() if q in reached)
    assert reached==set(range(len(table)//2+1))
    boot(table, steps)
    print("local rules and boot passed")

    merged=closure(table,n,words)
    count, stats=precise(table,n,words)
    assert merged[:2]==(2998,4398) and count==202816
    summary=dict(phases=merged[1],gates=merged[1]-1+sum(merged[2].values()),
        return_25=merged[0],return_26=merged[1]-merged[0]-1,
        longest_phase=merged[4],dummy_L=merged[2]["L"],dummy_C=merged[2]["C"],
        dummy_O=merged[2]["O"],halt_routes=1,instructions=merged[0],
        steps=steps,state=127,head=-10,address=342,ones=581)
    evidence=dict(init=[min(results[:-2]),max(results).bit_length(),results[-2].bit_length()],
                  sha256=ids["machine.tm"])
    assert all(info[k]==v for k,v in summary.items())
    assert all(k not in info or info[k]==v for k,v in evidence.items())
    assert not set(merged[2])-set("CLO")
    print(n,"working states, boot clock",steps,"peak phase",merged[4],
          "max extra tests",merged[5],"phase sum",sum(merged[-1]))
    if candidate:
        print("Candidate mode. Verified table, word, layout and numeric replay fields.")
        print("Review any changed time bounds and any extra metadata separately.")
        return
    assert n==178 and merged[2:6]==(Counter(L=58,O=3,C=2),2707,333,2)
    assert stats==Counter(phases=4106,longest=333,extra=2,halt=1)
    assert info==dict(**summary,**evidence,extra=[21,77,20,-24,[[79,-12],[119,-12]]])
    old=recover179(inputs["selected.layout"],words,table,labels,edges)
    compare(old,table,words,merged[-1])
    regress(table,words)
    print("Pinned SEFA178 verified. Every replay field agrees.")


if __name__=="__main__":
    args=argv[1:]
    candidate=args[:1]==["--candidate"]
    if candidate:
        args=args[1:]
    if len(args)>1:
        raise SystemExit("Usage: python -B -I -S check_sefa178.py [--candidate] [folder]")
    test(Path(args[0]) if args else Path(__file__).resolve().parent,candidate)
