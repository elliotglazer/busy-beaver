#!/usr/bin/env python3
"""Independent finite replay for PRA145, with optional parallel PRA146 replay.
Python 3.10+. Run python -B -I -S check_pra145.py [folder [PRA146-folder]]
All inputs are read-only. The default input folder is the script directory.
The nine PRA146 and earlier PRA147 formulas are checked without either table.
"""
import json
from math import isqrt
from collections import Counter, deque
from hashlib import sha256
from pathlib import Path
from sys import argv

if not __debug__:
    raise SystemExit("Use an interpreter with assertions enabled.")

SLOTS = "OTRBCLSW"
WINDOW = f"{2**40-1-598:040b}1000101011"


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


def boot(table, steps, state):
    # Coordinates translated so the initial head is at 49.
    ones = set()
    q, head = 0, 49
    for _ in range(steps):
        w, dx, q = table[q, int(head in ones)]
        (ones.add if w else ones.discard)(head)
        head += dx
    left = "1"*443 + "00" + "".join("1"*(x+1)+"0" for x in (0,0,9,0,30,0,49))
    goal = {j for j, c in enumerate(left[::-1] + WINDOW + "001", -len(left)) if c == "1"}
    assert (q, head, ones) == (state, 39, goal)
    assert len(ones) == 579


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


def closure(table, n, words, state):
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
    phases = deque([(start, seed, state, 39, bytes(map(int, WINDOW)))])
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
    assert sum(1 for op,_,_ in code if op=='-W')==2
    print("  sites", end, "entry", start, "fetch", 0, "phases", len(widths),
          "max moves", max(widths), "returns", dict(returns))
    print("  distinct windows", len(set(seen.values())), "max extra tests", max(gatecounts),
          "extra tests", dict(sorted(skips.items())))
    return end, len(widths), skips, len(set(seen.values())), max(widths), max(gatecounts), widths


def precise(table, n, words, state):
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
    work=[(state,39,int(WINDOW[::-1],2),start,sum(bit(r) for r in "RCSW"))]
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



# One-based row numbers in the PRA146 ordering, read in PRA145 order.
NEW_TO_OLD=(2,3,4,5,6,1,7,8,9)
OLD_TO_NEW=(6,1,2,3,4,5,7,8,9)


def permute(v):
    return [v[i-1] for i in NEW_TO_OLD]


def rows(n):
    # Point pairing is E. P() elsewhere is the file's list pairing.
    def I(x,y): return x+y+"*"
    def E(x,y): return I(x,y)+"+"
    def ap(f,x): return I(x,f)
    def S(x): return ap("Z+",x)
    def T(x): return I(x,"Z")
    def H(x): return E("Z",x)
    def D(x,y,z):
        if n!=147:
            x,y=y,x
        return ap("Z",E(x,E(y,z)))
    a,b,c="ABC"
    def L(x): return ap(c,x)
    def N(x): return ap(T(c),E(b,x))
    h=ap(T(c),"Z")
    eqs=[
        I(N(S(a)),L(N(a))),
        I(L(h),D(L("Z"),L(S(h)),L(b))),
        E(I(c,b),I(ap(a,c),ap(a,b))),
        I(ap(T(c if n!=147 else a),E(b,"Z")),b),
        E(I(c,a),I(E(b,a),ap(H(c),b))),
        I(ap(I(a,c),b),L(ap(a,b))),
        I(b,D(a,a,b)),
        E(I(c,b),E(I(c,a),I(b,a))),
        I(E(ap(a,b),L(b)),ap(E(a,c),b)),
    ]
    return permute(eqs) if n==145 else eqs


PINS={
    145:{
        "machine.tm":"c8576df4e9f3b83f3e6270d54605b1b6dcf455468f9a0c36cbe2b615524ea165",
        "word.txt":"b55edcff1b14adc57919d620c528a9d115c63ca53a208f905725ccc9951fb03f",
        "selected.layout":"25fa750eb842276b373afaab9a6b68b4cc81fac9c9c18f47273fe060670c177d",
        "replay.json":"c8f77166e2ed7e0eace760d92b3fdcc45b50913e3b93d3e69497de5a4901b86f",
    },
    146:{
        "machine.tm":"d38a4f8100965d4dfc0aae791554dff9209ef6dc56b89d6d35446138187a4867",
        "word.txt":"630cec9d2eded9cbf5f87ba70a4e01a02abfd4bf2d7a8e67621ac88f9190fc15",
        "selected.layout":"81c863ddd33babc3d7144348de3a4ce01f2d3c6325c363ac210da6b35231d4f7",
        "replay.json":"e64971b400d9308a688dfe59b439c525b5ec4eaba819bc858bcf32d4592d32b5",
    },
    147:{
        "machine.tm":"1f7b6ac85fa5cebaf6ae07efb3c79aa6d80c22115c294f2a9737ecf9d7921c56",
        "word.txt":"add85909e8da34ac1d612175743b706bec68c21831b42d8becbe50c0f4a6396e",
    }
}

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


def decoder(tree, edges, entry, head, reset):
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

    assert walk(entry,"10010",parse_tree(tree))==140
    assert walk(head,"10101",parse_tree("((Z(C*))+)"))==4
    assert turn(reset,"000",0)==4
    assert turn(turn(reset,"",1),"1",1)==3

def materialize(raw,words,n):
    tag,tree,*args=raw.decode("ascii").split()
    selectors=["0.0","1.0","2.0","3.2","4.0","5.0","6.0","7.0","8.0"]
    assert tag==",".join(permute(selectors) if n==145 else selectors)+","
    assert tree.replace("(","").replace(")","")=="".join(words)
    cost,entry,head,reset,compare,*pairs=map(int,args)
    assert len(pairs)==2*(cost-int(compare<0))
    assert n==93+cost
    expected={145:(52,56,7,33,-1),146:(53,57,15,53,-1)}
    assert (cost,entry,head,reset,compare)==expected[n]
    edges={(k//2,k%2):v for k,v in enumerate(pairs,12)}
    decoder(tree,edges,entry,head,reset)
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

    # The last working state is a separate comparator.
    table[40,0]=0,-1,n-1
    table[n-1,0]=0,-1,120
    table[n-1,1]=1,-1,69
    table[120,1]=1,-1,62
    assert len(table)==2*n
    return table

def discrimination():
    # Check ordinary-number interpretations of the two discriminator formats.
    def pair(x,y):
        return 2*P(y,x)+1
    def unpack(z):
        assert z%2==1
        t=z//2
        s=(isqrt(8*t+1)-1)//2
        x=t-s*(s+1)//2
        assert 0<=x<=s
        return x,s-x
    def g(raw,new):
        if not raw%2:
            return 0
        a,e=unpack(raw)
        if not e%2:
            return a if e==0 else 0
        b,z=unpack(e)
        if a==b:
            return z
        return b if new else a
    assert g(0,True)==0
    for x in range(32):
        assert g(pair(x,0),True)==x
        for y in range(32):
            for z in range(32):
                old=pair(x,pair(y,z))
                new=pair(y,pair(x,z))
                assert g(new,True)==g(old,False)==(z if x==y else x)
    assert g(pair(0,pair(1,2)),False)!=g(pair(0,pair(1,2)),True)
    print("32768 ordinary discriminator examples, both encodings.")



def check_permutation():
    assert sorted(NEW_TO_OLD)==list(range(1,10))
    assert NEW_TO_OLD[-1]==9
    assert tuple(permute(OLD_TO_NEW))==tuple(range(1,10))
    assert [rows(145)[i-1] for i in OLD_TO_NEW]==rows(146)
    assert [i for i,(x,y) in enumerate(zip(rows(146),rows(147)),1) if x!=y]==[2,4]
    assert listing(rows(145))!=listing(rows(146))
    for n in (145,146,147):
        payload=("\n".join(rows(n))+"\n").encode("ascii")
        assert sha256(payload).hexdigest()==PINS[n]["word.txt"]
    print("PRA145 rows in PRA146 numbering",NEW_TO_OLD)


def startup(words,n):
    terms,premises=zip(*map(parse,words))
    expected={145:(0,1,0,1,0,0,0,2,0),146:(0,0,1,0,1,0,0,2,0)}
    assert premises==expected[n]
    assert len(words)==9 and sum(map(len,words))==140 and "C" in words[-1]
    old=[parse(w)[0] for w in rows(146)]
    outputs=[]
    for a in range(9,-1,-1):
        env=dict(A=a,B=0,C=40-a,Z=0)
        block=[value(t,env) for t in terms]
        previous=[value(t,env) for t in old]
        assert block==(permute(previous) if n==145 else previous)
        outputs.extend(block)
    peak=max(outputs)
    result=[min(outputs[:-2]),peak.bit_length(),outputs[-2].bit_length()]
    assert result==[342,688,43] and outputs.index(342)==87
    index=outputs.index(peak)+1
    assert index==(82 if n==145 else 83)
    assert outputs[-2:]==[8792894377683,29006453860414]
    assert outputs[-1]>=40 and outputs[-1].bit_length()==45
    # Special partial header C*+, visited without the ordinary leading Z.
    header=2*P(30,0)+1
    assert header==931
    assert P(6,P(2,0))==48
    observations=[u+1 for u in reversed([header]+outputs[:-2])]+[6]
    assert len(observations)==90 and 2 not in observations
    assert observations[-2:]==[932,6]
    print("  initial summary",result,"maximum at",index,"cache and discard",outputs[-2:])
    maxima=[max(outputs[j::9]).bit_length() for j in range(9)]
    oldmax=[86,688,44,43,86,43,56,44,45]
    assert maxima==(permute(oldmax) if n==145 else oldmax)
    print("  maximum bits per row",maxima)
    return result


def regression(table,words,n,steps):
    # No hash is consulted when rejecting deliberately altered inputs.
    for key in ((117,0),(63,1),(61,1),(120,1),(127,0)):
        fake=dict(table)
        w,dx,q=fake[key]
        assert q!=44
        fake[key]=w,dx,44
        try:
            precise(fake,n,words,127)
        except AssertionError:
            print("  rejected altered controller row",key)
        else:
            raise AssertionError(("accepted bad transition",key))
    other=146 if n==145 else 145
    try:
        precise(table,n,rows(other),127)
    except AssertionError:
        print("  rejected PRA",other,"word on PRA",n,"table")
    else:
        raise AssertionError("unexpected proof-word order accepted")
    for clock in (steps-1,{145:433098,146:430128}[n]):
        try:
            boot(table,clock,127)
        except AssertionError:
            print("  rejected wrong clock",clock)
        else:
            raise AssertionError("bad clock passed")


def evaluate(root,n):
    evidence={k:(root/k).read_bytes().replace(b"\r\n",b"\n") for k in PINS[n]}
    for key,data in evidence.items():
        assert sha256(data).hexdigest()==PINS[n][key], key
    print("PRA",n,PINS[n]["machine.tm"])
    words=evidence["word.txt"].decode("ascii").splitlines()
    assert words==rows(n)
    summary=startup(words,n)
    table=read_machine(evidence["machine.tm"],n)
    assert materialize(evidence["selected.layout"],words,n)==table
    print("  reconstructed every transition from H3 layout and 93 retained states")
    # Directed graph reachability, unconstrained choices of read-bits.
    reached={0}
    for _ in range(n):
        reached.update(dst for (q,b),(_,_,dst) in table.items() if q in reached)
    assert reached==set(range(n+1))
    local(table)
    state,longest,expected=127,351,140160
    steps,total,extra={145:(430128,388345,[9402,3]),146:(433098,401191,[7033,3])}[n]
    boot(table,steps,state)
    print("  file rules and boot verified at",steps,"state",state)
    merged=closure(table,n,words,state)
    count,stats=precise(table,n,words,state)
    assert merged[:6]==(2044,3006,Counter(L=24,C=2,O=3),1847,longest,2)
    assert sum(merged[-1])==total
    assert count==expected and stats==Counter(phases=2808,longest=longest,extra=2,halt=1)
    print("  phase sum",total)
    replay=dict(phases=merged[1],gates=merged[1]-1+sum(merged[2].values()),
            return_25=merged[0],return_26=merged[1]-merged[0]-1,
            longest_phase=merged[4],dummy_L=merged[2]["L"],dummy_C=merged[2]["C"],
            dummy_O=merged[2]["O"],halt_routes=1,instructions=merged[0],
            steps=steps,state=state,head=-10,address=598,ones=579,init=summary,
            sha256=PINS[n]["machine.tm"],extra=extra)
    # 'extra' is a pinned search annotation only.
    assert json.loads(evidence["replay.json"])==replay
    print("  replay data verified")
    regression(table,words,n,steps)


if __name__=="__main__":
    if len(argv)>3:
        raise SystemExit("Usage: python -B -I -S check_pra145.py [folder [PRA146-folder]]")
    check_permutation()
    discrimination()
    evaluate(Path(argv[1]) if len(argv)>1 else Path(__file__).resolve().parent,145)
    if len(argv)==3:
        evaluate(Path(argv[2]),146)
    print("All requested finite checks passed.")
