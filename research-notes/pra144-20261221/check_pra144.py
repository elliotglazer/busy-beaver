#!/usr/bin/env python3
"""PRA144 independent finite replay and comparison with published PRA145.
Python 3.10+. Run python -B -I -S check_pra144.py [folder [PRA145-folder]]
Only the new four inputs are needed. With an optional PRA145 directory,
its four inputs are checked as well. Nothing is written.
"""
import json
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


def boot(table, steps, state, follow=None):
    # Coordinates translated so the initial head is at 49.
    ones = set()
    q, head = 0, 49
    for _ in range(steps):
        if follow and q in (74,78,131) and head in ones:
            follow(q,head,ones.__contains__)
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


def closure(table, n, words, state, follow=None):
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
    halted,events = 0,[]
    while phases:
        pc, may, q, i, incoming = phases.popleft()
        if follow:
            follow(None,None,None)
        issued=[]
        entry=q
        assert may <= allowed[pc]
        t, dummy = 0, 0
        x = bytearray(incoming)
        while q != n:
            if i == -1:
                assert x[0] == 1 and (8 <= q <= 15 or 17 <= q <= 24)
                actual = "+" + SLOTS[q-8] if q < 16 else "-" + SLOTS[q-17]
                issued.append((actual,bytes(x)))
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
            if follow and q in (74,78,131) and x[i]:
                follow(q,i,x.__getitem__)
            x[i], dx, q = table[q, x[i]]
            i += dx
            t += 1
        else:
            assert pc == end
            halted += 1
        assert t > 0
        events.append((pc,entry,incoming,may,issued,q==n,i,bytes(x)))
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
    return end, len(widths), skips, len(set(seen.values())), max(widths), max(gatecounts), widths, events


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


def rows():
    # Point pairing is E. P() elsewhere is the file's list pairing.
    def I(x,y): return x+y+"*"
    def E(x,y): return I(x,y)+"+"
    def ap(f,x): return I(x,f)
    def S(x): return ap("Z+",x)
    def T(x): return I(x,"Z")
    def H(x): return E("Z",x)
    def D(x,y,z): return ap("Z",E(y,E(x,z)))
    a,b,c="ABC"
    def L(x): return ap(c,x)
    def N(x): return ap(T(c),E(b,x))
    h=ap(T(c),"Z")
    return [
        I(L(h),D(L("Z"),L(S(h)),L(b))),
        E(I(c,b),I(ap(a,c),ap(a,b))),
        I(ap(T(c),E(b,"Z")),b),
        E(I(c,a),I(E(b,a),ap(H(c),b))),
        I(ap(I(a,c),b),L(ap(a,b))),
        I(N(S(a)),L(N(a))),
        I(b,D(a,a,b)),
        E(I(c,b),E(I(c,a),I(b,a))),
        I(E(ap(a,b),L(b)),ap(E(a,c),b)),
    ]


# Previous hashes from elliotglazer/busy-beaver commit
# c8dccccc186b24ca6ac2bc5ded30d0e149076335, research-notes/pra145-20261221.
PINS={
    144:{
        "machine.tm":"32bf762fc88e2088ad805bd6cadede9bca9be5af09c725e164116938d77d495e",
        "word.txt":"b55edcff1b14adc57919d620c528a9d115c63ca53a208f905725ccc9951fb03f",
        "selected.layout":"af085424af0e014c03dae44639e4b970bccd5f2f630e28f25988e18a967f582d",
        "replay.json":"99448a14479f741c03ecd704892643dda24392309d9f26ea053186a79d8f5166",
    },
    145:{
        "machine.tm":"c8576df4e9f3b83f3e6270d54605b1b6dcf455468f9a0c36cbe2b615524ea165",
        "word.txt":"b55edcff1b14adc57919d620c528a9d115c63ca53a208f905725ccc9951fb03f",
        "selected.layout":"25fa750eb842276b373afaab9a6b68b4cc81fac9c9c18f47273fe060670c177d",
        "replay.json":"c8f77166e2ed7e0eace760d92b3fdcc45b50913e3b93d3e69497de5a4901b86f",
    },
}

TAGS={144:"0.0,1.0,2.0,3.0,4.0,5.0,6.0,7.0,8.0,",
      145:"1.0,2.0,3.2,4.0,5.0,0.0,6.0,7.0,8.0,"}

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
    assert tag==TAGS[n]
    assert tree.replace("(","").replace(")","")=="".join(words)
    cost,entry,head,reset,compare,*pairs=map(int,args)
    assert len(pairs)==2*(cost-int(compare<0))
    assert n==93+cost
    expected={145:(52,56,7,33,-1),144:(51,55,7,33,-1)}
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


def reconstruct(layout,words,new):
    # Undo the relabeling. Old 12 and 44 shared their edge to 11 on zero.
    tag,tree,*numbers=layout.decode("ascii").split()
    wires=list(map(int,numbers[5:]))
    def edge(q,b):
        return wires[2*(q-6)+b]
    assert (edge(10,1),edge(12,0),edge(12,1))==(-34,11,-10)
    def undo(q,b):
        if q==44:
            return (11,3)[b]
        if (q,b)==(45,1):
            return 44
        if (q,b)==(12,1):
            return 1
        if (q,b)==(10,1):
            return 15
        v=edge(q-int(q>44),b)
        return v+int(v>=44)-int(v<=-44)
    parts=[TAGS[145],tree,"52","56","7","33","-1"]
    parts.extend(str(undo(q,b)) for q in range(6,57) for b in range(2))
    before=(" ".join(parts)+"\n").encode("ascii")
    assert sha256(before).hexdigest()==PINS[145]["selected.layout"]
    old=materialize(before,words,145)
    assert sha256(encode(old)).hexdigest()==PINS[145]["machine.tm"]
    assert read_machine(encode(old),145)==old
    changed=set()
    for (q,b),(w,dx,r) in old.items():
        if new[project(q),b]!=(w,dx,project(r)):
            changed.add((q,b))
    assert changed=={(74,1),(78,1),(131,1)}
    print("  recovered published PRA145 layout and table, three exceptional rows")
    return old,before


def project(u):
    return 78 if u==131 else u-int(u>131)


def compare(old,new,words,observed):
    # One old transition versus each short path. These checks operate on
    # actual reads, independently of the symbolic tree routes.
    hits,delay=Counter(),[0]
    paths={
        74:("01", (74,102,98,72,71,132,89),81),
        78:("01", (78,74,73),69),
        131:("111",(78,74,102,101,86),60),
    }
    def follow(q,i,read):
        if q is None:
            delay.append(0)
            return
        suffix,path,exitq=paths[q]
        assert all(read(i+j)==int(b) for j,b in enumerate(reversed(suffix)))
        assert old[q,1]==(1,-1,exitq)
        u,j=project(q),i
        for expected in path:
            assert u==expected and i<=j<i+len(suffix)
            x=int(read(j))
            w,dx,u=new[u,x]
            assert w==x
            j+=dx
        assert (u,j)==(project(exitq),i-1)
        hits[q]+=1
        delay[-1]+=len(path)-1

    boot(old,430128,127,follow)
    assert hits==Counter({131:495}) and delay==[1980]
    print("  boot path counts",dict(hits),"extra moves",delay[0])
    hits.clear()
    delay.clear()
    previous=closure(old,145,words,127,follow)
    assert previous[:6]==observed[:6]
    assert previous[7]==observed[7]
    assert sum(previous[6])==388345 and len(delay)==len(previous[6])
    assert [w+d for w,d in zip(previous[6],delay)]==observed[6]
    assert hits==Counter({74:81,78:44,131:30}) and sum(delay)==694
    print("  phase path counts",dict(hits),"extra moves",sum(delay))
    print("  phase delays",sorted(Counter(delay).items()))
    longest=[i for i,w in enumerate(observed[6]) if w==351]
    assert longest==[2909] and previous[6][2909]==351
    print("  maximum phases",longest)
    for i in longest:
        pc,entry,incoming,may,issued,halt,pos,out=observed[7][i]
        assert (pc,entry,[e[0] for e in issued],delay[i])==(2007,25,["-L","-C","-B"],0)
        assert "".join(map(str,incoming))==f"{2**40-1-246:040b}1000101011"
        print("  slowest site",pc,"entry",entry,"requests",[e[0] for e in issued],
              "starting bits","".join(map(str,incoming)),"extra moves",delay[i])

def startup(words):
    terms,premises=zip(*map(parse,words))
    assert premises==(0,1,0,1,0,0,0,2,0)
    assert len(words)==9 and sum(map(len,words))==140 and "C" in words[-1]
    outputs=[value(term,dict(A=a,B=0,C=40-a,Z=0))
             for a in range(9,-1,-1) for term in terms]
    assert [max(outputs[j::9]).bit_length() for j in range(9)]==[688,44,43,86,43,86,56,44,45]
    assert outputs[-2:]==[8792894377683,29006453860414] and outputs[-1]>=40
    assert outputs.index(max(outputs))==81 and min(outputs[:-2])==342
    header=2*P(30,0)+1
    assert header==931 and P(6,P(2,0))==48
    observations=[u+1 for u in reversed([header]+outputs[:-2])]+[6]
    assert len(observations)==90 and 2 not in observations and observations[-2:]==[932,6]
    return [min(outputs[:-2]),max(outputs).bit_length(),outputs[-2].bit_length()]


def regression(table,words):
    # Discard the hash and metadata constraints for these negative tests.
    for key,wrong in [((78,1),(1,-1,69)),((78,1),(1,-1,60)),
                      ((74,1),(1,-1,81)),((102,1),(1,-1,98)),
                      ((132,0),(0,-1,88)),((127,0),(0,-1,44))]:
        fake=dict(table)
        assert fake[key]!=wrong
        fake[key]=wrong
        try:
            precise(fake,144,words,127)
        except AssertionError:
            print("  rejected altered transition",key,"->",wrong)
        else:
            raise AssertionError(("accepted altered transition",key))
    for clock in (432107,430128):
        try:
            boot(table,clock,127)
        except AssertionError:
            print("  rejected clock",clock)
        else:
            raise AssertionError("bad clock passed")


def read_inputs(root,n):
    data={k:(root/k).read_bytes().replace(b"\r\n",b"\n") for k in PINS[n]}
    for key,blob in data.items():
        assert sha256(blob).hexdigest()==PINS[n][key],key
    return data


def verify(root,reference=None):
    evidence=read_inputs(root,144)
    words=evidence["word.txt"].decode("ascii").splitlines()
    assert words==rows() and PINS[145]["word.txt"]==PINS[144]["word.txt"]
    print("PRA144",PINS[144]["machine.tm"])
    summary=startup(words)
    assert summary==[342,688,43]
    tm=read_machine(evidence["machine.tm"],144)
    raw=evidence["selected.layout"]
    assert materialize(raw,words,144)==tm
    old,before=reconstruct(raw,words,tm)
    if reference is not None:
        prior=read_inputs(reference,145)
        assert prior["selected.layout"]==before and prior["machine.tm"]==encode(old)
        assert prior["word.txt"]==evidence["word.txt"]
        print("  all four published files agree with their pinned hashes")
    for n,t in [(144,tm),(145,old)]:
        reached={0}
        for _ in range(n):
            reached.update(dst for (q,b),(_,_,dst) in t.items() if q in reached)
        assert reached==set(range(n+1))
        local(t)
    boot(tm,432108,127)
    print("  boot passed at move 432108, state 127")
    merged=closure(tm,144,words,127)
    assert merged[:6]==(2044,3006,Counter(L=24,C=2,O=3),1847,351,2)
    assert sum(merged[6])==389039
    print("  phase sum",sum(merged[6]))
    compare(old,tm,words,merged)
    for n,t in [(144,tm),(145,old)]:
        count,stats=precise(t,n,words,127)
        assert count==140160 and stats==Counter(phases=2808,longest=351,extra=2,halt=1)
    replay=dict(phases=merged[1],gates=merged[1]-1+sum(merged[2].values()),
            return_25=merged[0],return_26=merged[1]-merged[0]-1,
            longest_phase=merged[4],dummy_L=merged[2]["L"],dummy_C=merged[2]["C"],
            dummy_O=merged[2]["O"],halt_routes=1,instructions=merged[0],
            steps=432108,state=127,head=-10,address=598,ones=579,init=summary,
            sha256=PINS[144]["machine.tm"],extra=[12,44,11,-10,[[21,-34]]])
    assert json.loads(evidence["replay.json"])==replay
    regression(tm,words)
    print("All finite checks passed.")


if __name__=="__main__":
    if len(argv)>3:
        raise SystemExit("Usage: python -B -I -S check_pra144.py [folder [PRA145-folder]]")
    verify(Path(argv[1]) if len(argv)>1 else Path(__file__).resolve().parent,
           Path(argv[2]) if len(argv)==3 else None)
