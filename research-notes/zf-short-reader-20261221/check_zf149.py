"""Read-only independent verification of the 149-letter ZF Fusion tie.

    python -I -B check_zf149.py DIRECTORY [--template template130.tm]
                                     [--compare ORIGINAL_ZF145_DIRECTORY]
The directory supplies machine.tm, word.txt and selected.layout.
No external generator, replay metadata or SAT/packing code is used.
The optional template is the engine/template130.tm file at the cited
revision. LF Git hashes are checked after CRLF normalization. The results
are finite data for the mathematical argument, not a proof assistant run.
"""
from argparse import ArgumentParser
from collections import Counter, deque
from hashlib import sha256
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")

REG = "OTRBCLSW"
CURRENT = (432506, 127, 444, 31, 342)


def rows():
    a,b,c,z = "ABCZ"
    def I(x,y): return x+y+"*"
    def E(x,y): return I(x,y)+"+"
    def app(f,x): return I(x,f)
    def P(x,y): return E(y,x)
    def Q(x): return P(z,x)
    def T(x,y): return app(z,P(x,y))
    def D(x,y,t): return T(P(x,t),y)
    # Row one alone exchanges a and b relative to the proof notation.
    d = Q(c)
    s = T(d,Q(a))
    v = T(T(d,b),a)
    H = app(c,z)
    cb = app(c,b)
    return [
        I(T(s,b),app(app(z,P(c,a)),v)),
        I(D(c,b,app(a,c)),D(c,b,app(a,b))),
        I(P(cb,app(a,b)),app(P(c,a),b)),
        I(app(app(a,c),b),app(a,cb)),
        I(cb,app(app(c,H),P(cb,a))),
        E(I(b,c),I(a,D(c,b,a))),
        E(I(c,a),I(app(Q(a),b),P(c,b))),
        E(I(c,a),E(I(b,a),I(b,c))),
    ]


def pair(x, y):
    return (x+y)*(x+y+1)//2 + y


def first_epoch(program, c):
    def value(row, a):
        stack = []
        for letter in row:
            if letter == "*":
                y, x = stack.pop(), stack.pop()
                stack.append(2*pair(y, x))
            elif letter == "+":
                stack[-1] += 1
            else:
                stack.append({"A":a, "B":0, "C":c+10-a, "Z":0}[letter])
        only, = stack
        return only

    def shape(tree):
        return tree[0] == "*" or (tree[0] == "+" and tree[1][0] == "*"
                and tree[1][1][0] == "*" and shape(tree[1][2]))

    # For the extraction of a derivation, every antecedent is even.
    premises = []
    for index,row in enumerate(program,1):
        trees = []
        for ch in row:
            if ch == "*":
                right,left = trees.pop(),trees.pop()
                trees.append((ch,left,right))
            elif ch == "+":
                trees.append((ch,trees.pop()))
            else:
                trees.append((ch,))
        tree, = trees
        assert shape(tree)
        amount = 0
        while tree[0] == "+":
            amount += 1
            tree = tree[1][2]
        premises.append(amount)
    assert premises == [0,0,0,0,0,1,1,2] and "C" in program[-1]

    # Exact, unsaturated evaluation. Avoid materializing the huge stack
    # integer: apply the shift identity to its spine as a list.
    h = 2*pair(c, 0)+1
    out = [value(row, a) for a in reversed(range(10)) for row in program]
    assert len(out) == 80 and out[-1] >= c+10 > 1 and out[-2] != 1
    assert pair(1, pair(0, 0)) == 1 and pair(6, pair(2, 0)) == 48
    stack = [r+1 for r in out[-3::-1]]+[h+1,6,2]
    assert len(stack) == 81 and 2 not in stack[:-1]
    assert stack[-1] == 2 and pair(2+1, 0) == 6
    return dict(header=h, min_first78=min(out[:-2]), F79=out[-2], F80=out[-1],
                max_bits=max(t.bit_length() for t in out),
                nips=len(stack)-1, first_regular_cursor=2)


def table(data):
    tr = {}
    for row in data.decode("ascii").splitlines():
        p, b, w, d, q = row.split()
        key = int(p), int(b)
        assert key not in tr and w in ("0","1") and d in ("L","R")
        tr[key] = int(w), (1 if d == "R" else -1), int(q)
    n = len(tr)//2
    assert set(tr) == {(p,b) for p in range(n) for b in [0,1]}
    assert all(0 <= q <= n for _,_,q in tr.values())
    assert [(k,v) for k,v in tr.items() if v[2] == n] == [((44,0),(0,-1,n))]
    seen, todo = {0}, [0]
    while todo:
        p = todo.pop()
        if p == n:
            continue
        for b in [0,1]:
            q = tr[p,b][2]
            if q not in seen:
                seen.add(q)
                todo.append(q)
    assert seen == set(range(n+1))
    return tr, n


def tiles(tr):
    for p in range(7, 25):
        assert tr[p,0] == (0,-1,{7:47,16:3}.get(p,p-1))
    for p in [6,*range(7,27),47]:
        assert tr[p,1] == (1,1 if p in (6,25,26) else -1,p)
    # Local identities from the unary companion. All intermediate head
    # positions must stay inside the indicated tile. Last is an alternative
    # stopping point for the exceptional first W debit.
    cases = """
    47 0 0 1 2 -1 1
    2 0 11 1 47 -1 01
    6 0 00 2 26 2 00
    6 0 01 3 6 1 01
    3 1 01 3 6 2 01
    3 1 11 7 5 2 10
    2 1 001 2 5 3 010
    5 1 01 5 5 2 10
    5 1 001 4 5 3 010
    5 1 0001 4 25 3 0011
    3 0 0011 3 25 1 0101
    25 0 01 2 25 2 01
    25 0 001 9 25 3 001
    3 0 001 4 25 2 010
    """
    for case in cases.strip().splitlines():
        q, x, before, moves, z, y, after = case.split()
        q, x, tape = int(q), int(x), bytearray(map(int,before))
        for _ in range(int(moves)):
            assert 0 <= x < len(tape)
            tape[x], shift, q = tr[q,tape[x]]
            x += shift
        assert (q,x,tape) == (int(z),int(y),bytes(map(int,after))), case


def window(a):
    assert 0 <= a < 2**39
    return bytes(map(int, f"{2**40-1-a:040b}"+"1000101011"))


def blank(tr, cut):
    steps, state, padding, c, addr = cut
    assert steps > 0 and padding >= 0 and c >= 1
    # Head initially at absolute zero, cap at absolute -49.
    q, x, ones = 0, 0, set()
    for _ in range(steps):
        w, dx, q = tr[q,int(x in ones)]
        (ones.add if w else ones.discard)(x)
        x += dx
    regs = (0,0,9,0,c,0,49)
    file = "1"*padding+"00"+"".join("1"*(v+1)+"0" for v in regs)
    wanted = {-50-j for j,b in enumerate(file) if b == "1"}
    wanted |= {j-49 for j,b in enumerate(window(addr)+bytes([0,0,1])) if b}
    assert (q,x) == (state,-10) and wanted == ones, (q,x,ones ^ wanted)
    return dict(steps=steps, state=q, head=x, padding=padding, C=c,
                address=addr, ones=len(ones))


def assemble(program):
    # Emit in forward execution order with descending addresses. Only
    # the macro entry numbers below are tied to the historical numbering.
    g = {}
    pc = 2103

    def step(r, ok=None, zero=None):
        nonlocal pc
        assert r in REG and pc not in g
        target = pc-1 if ok is None else ok
        g[pc] = (r,(target,)) if zero is None else (r,(target,zero))
        pc -= 1

    def drain(r, targets, exit=None):
        start = pc
        step(r, None if targets else start,
             start-1-len(targets) if exit is None else exit)
        for j,x in enumerate(targets):
            step(x, start if j+1 == len(targets) else None)

    def split(r):
        # Inverse diagonal step. A rollover moves O to L and adds one.
        start = pc
        step(r, zero=start-6)
        step("L", zero=start-3)
        step("O", start)
        drain("O","L")
        step("L", start)
        drain("O",r)

    def pack(targets):
        start = pc
        step("T")
        step("L", zero=start-3)
        step("O", start)
        drain("T","L")
        step("L", start-1, start-6)
        drain("O",targets)

    def letters(text):
        for ch in text:
            if ch == "+":
                step("T")
            elif ch == "*":
                split("S")
                pack("TT")
            else:
                drain("S","L")
                pack("S")
                if ch != "Z":
                    r = "R" if ch == "A" else ch
                    drain(r,"LT")
                    drain("L",r)

    step("S", zero=2099)
    step("O")
    drain("O","S",2087)
    drain("T","")
    assert pc == 2098
    step("T")
    step("C", zero=2095)
    step("W",2098)
    pack("S")
    assert pc == 2087
    split("W")
    drain("L","R")
    assert pc == 2077
    split("W")
    drain("L","B")
    step("R", zero=13)
    step("R", zero=54)
    letters("Z")
    assert pc == 2055
    letters("C*+")
    assert pc == 2022
    step("C")
    letters("".join(program))
    assert pc == 55
    step("R",2022,54)
    letters("B*")
    assert pc == 22
    step("C", zero=20)
    step("T",22,16)
    drain("B","TT")
    step("T",22,16)
    drain("B","T")
    step("C",2066,13)
    step("C", zero=10)
    step("C", zero=10)
    step("C",10,-1)
    drain("C","")
    split("S")
    drain("L","C",2103)
    assert pc == -1 and set(g) == set(range(2104))
    assert Counter(len(out) for _,out in g.values()) == {1:1118, 2:986}
    return g


def check_routes(tr, n, g, cut, limit):
    # Treat missing W as the virtual value 1 from the beginning. The
    # first W success installs a zero slot, possibly clearing S as well.
    initial = set("SRCW")
    def cases(i, mask):
        r, targets = g[i]
        yield 25, targets[0], mask | {r}
        if len(targets) == 2:
            yield 26, targets[1], mask - {r}

    # Forward union analysis of possible positive slots. Deliberately
    # include BOTH outcomes of every subtraction. No supplied mask used.
    may, todo = {2055:initial}, deque([2055])
    while todo:
        i = todo.popleft()
        for _,j,after in cases(i,may[i]):
            if j >= 0 and (j not in may or not after <= may[j]):
                may[j] = may.get(j,set()) | after
                todo.append(j)
    assert set(may) == set(g) and {"W","S"} <= may[2087]
    assert all(r in may[i] for i,(r,arcs) in g.items() if len(arcs) == 2)

    # Infer the sole physical code of each site from a spanning traversal.
    # Every other incoming arc must reproduce exactly that same window.
    counts, codes = Counter(), {}
    queue = deque([(cut[1],39,window(cut[-1]),2055,initial)])
    while queue:
        q,x,u,i,after = queue.popleft()
        assert i == -1 or after <= may[i]
        counts["phases"] += 1
        tape = bytearray(u)
        dummy = 0
        for span in range(1,limit+1):
            assert 0 <= x < 50, (q,x,i)
            tape[x],dx,q = tr[q,tape[x]]
            x += dx
            if q == n:
                assert i == -1
                counts["halt"] += 1
                break
            if x != -1:
                continue
            assert tape[0] == 1 and (8 <= q <= 15 or 17 <= q <= 24)
            counts['visits'] += 1
            r = REG[q-8 if q <= 15 else q-17]
            if i == -1 or r != g[i][0] or (q <= 15) != (len(g[i][1]) == 1):
                assert q >= 17 and r in "CLO" and r not in after, (q,i,r,after)
                counts["dummy_"+r] += 1
                dummy += 1
                q,x = 26,0
                continue
            addr = sum((1-b) << (39-j) for j,b in enumerate(tape[:40]))
            assert tape == window(addr)
            if i in codes:
                assert codes[i] == addr, (i,codes[i],addr)
            else:
                codes[i] = addr
                for z,j,next_mask in cases(i,may[i]):
                    counts["return_"+str(z)] += 1
                    queue.append((z,0,bytes(tape),j,next_mask))
            break
        else:
            raise AssertionError(("routing phase too long",i,limit))
        counts["max_extra"] = max(counts["max_extra"],dummy)
        counts["max_span"] = max(counts["max_span"],span)
    assert set(codes) == set(g) and counts["halt"] == 1
    assert counts["phases"] == 1+2104+986
    return dict(counts, sites=len(codes), addresses=len(set(codes.values())))



def support_count(g,initial):
    """Additional unjoined support check, counting (site,support) only."""
    def bits(names):
        return sum(1<<REG.index(r) for r in names)
    work = [(2055,bits(initial))]
    seen, edges = set(), set()
    while work:
        i,before = work.pop()
        if i < 0 or (i,before) in seen:
            continue
        seen.add((i,before))
        r,arcs = g[i]
        bit = bits(r)
        if len(arcs)==1:
            edges.add((i,25))
            work.append((arcs[0],before | bit))
        elif before & bit:
            edges.add((i,25))
            work.append((arcs[0],before))
            work.append((arcs[0],before ^ bit))
        else:
            edges.add((i,26))
            work.append((arcs[1],before))
    assert (2087,bits("SCW")) in seen
    assert len(edges)==2104+986
    return len(seen)

def structure(tr, layout, reference, original=None):
    """Check both tree walks and compare each physical state and wire."""
    tags, tree, *fields = layout.decode("ascii").split()
    # The text tree, not the option-list row numbers, specifies all letters.
    assert len(tags.strip(',').split(',')) == 8
    cost,root,head,reset,comparison,*wires = map(int, fields)
    n = len(tr)//2
    assert n >= 131 and n == 93+cost and comparison == -1
    assert len(wires) == 2*(cost-1)
    old = sorted(set(range(70,111))-{75,76,92,93})
    kept = sorted(set(range(130))-set(old))
    assert len(kept) == 93
    labels = [69,69,61,60,62,52] + old + list(range(130,n-1))
    assert len(labels) == cost+5
    assert set(kept) | set(labels[6:]) | {n-1} == set(range(n))
    for j,wire in enumerate(wires):
        q,b = divmod(j,2)
        expected = (b,1 if wire < 0 else -1,labels[abs(wire)])
        if b == 1 and wire == 5:
            expected = (0,-1,9)
        assert tr[labels[6+q],b] == expected, (j,wire)
    assert tr[n-1,0] == (0,-1,120) and tr[n-1,1] == (1,-1,69)
    # Restore just the template ports and compare the 186 retained entries.
    ports = {
        (40,0): ((0,-1,120),(0,-1,n-1)),
        (44,0): ((0,-1,130),(0,-1,n)),
        (61,1): ((1,1,105),(1,1,labels[reset])),
        (63,1): ((1,-1,80),(1,-1,labels[head])),
        (117,0): ((0,-1,110),(0,-1,labels[root])),
        (120,1): ((1,1,87),(1,-1,62)),
    }
    if original is not None:
        # The published 165-letter table has three additional overrides.
        ports.update({(66,1):((0,-1,9),(1,1,58)),
                      (67,0):((0,-1,66),(1,-1,10)),
                      (67,1):((0,-1,17),(0,-1,66))})
    recovered = []
    for q in kept:
        for b in (0,1):
            orig,mod = ports.get((q,b),(tr[q,b],tr[q,b]))
            assert tr[q,b] == mod
            w,dx,dst = orig
            recovered.append(f"{q} {b} {w} {'R' if dx>0 else 'L'} {dst}\n")
    base = "".join(recovered).encode("ascii")
    assert sha256(base).hexdigest() == "066f838182107411b4cde6436dfce37ddf39ce4cb9586ffe85c816f67a76398b"
    if reference is not None:
        template = reference.read_bytes().replace(b"\r\n",b"\n")
        assert sha256(template).hexdigest() == "e940213094bc0a60429cc3e965d118ac7a3dfc78afa2c1d3894c4de59af09584"
        assert base == b"".join(line for line in template.splitlines(True)
                                if int(line.split()[0]) in kept)

    # The first character child is reached on 1. The label is local,
    # retaining the distinction between the two wires to physical 69.
    def parse(expr):
        stack = []
        for ch in reversed(expr):
            if ch == ")":
                stack.append(None)
            elif ch == "(":
                a,b,end = stack.pop(),stack.pop(),stack.pop()
                assert a and b and end is None
                stack.append((a,b))
            else:
                assert ch in "ABCZ*+"
                stack.append(ch)
        root, = stack
        return root

    depth = Counter()
    def travel(q, path, at, count=True):
        # Stop as soon as the new bit is consumed. A negative wire
        # moves back to a previously seen bit. Refuse a repeated pair.
        left, used, i = at, set(), at
        while i < len(path):
            assert 0 <= i and (i,q) not in used
            used.add((i,q))
            left = min(left,i)
            b = int(path[i])
            if q == 2 and b == 1:
                q,i = reset,i-1
            else:
                assert 6 <= q < len(labels)
                t = wires[2*(q-6)+b]
                q,i = abs(t),i+(-1 if t < 0 else 1)
        if count:
            depth[at-left] += 1
        return q

    slot_to_q, q_to_slot, unique = {}, {}, set()
    def walk(t, q, p):
        if isinstance(t,str):
            assert 0 <= q < 6 and "ABCZ*+"[q] == t, (p,t,q)
            return t
        assert 6 <= q < len(labels)
        bit = int(p[-1])
        assert slot_to_q.setdefault((t,bit),q) == q
        assert q_to_slot.setdefault(q,{}).setdefault(bit,t) == t
        unique.add(t)
        s = ""
        for subtree,b in zip(t,"10"):
            dest = travel(q,p+b,len(p))
            s += walk(subtree,dest,p+b)
        return s

    expected = rows() if original is None else original
    assert walk(parse(tree),root,"10010") == "".join(expected)
    prog_count = len(unique)
    assert walk(parse("(Z(C(*+)))"),head,"10101") == "ZC*+"
    assert travel(reset,"0000",3,False) == 4
    assert travel(reset,"11",0,False) == 3
    assert set(q_to_slot) == set(range(6,len(labels)))
    slots = Counter(b for _,b in slot_to_q)
    merges = [q for q in q_to_slot if len(q_to_slot[q]) == 2]
    same = [q for q in merges if q_to_slot[q][0] == q_to_slot[q][1]]
    doubled = len(slot_to_q) - len(unique)
    assert len(slot_to_q)-len(merges) == len(q_to_slot) == cost-1
    return dict(unique_program=prog_count, unique_including_header=len(unique),
                both_bits=doubled, left_slots=slots[1], right_slots=slots[0],
                same_subtree_local=sorted(same), distinct_subtree_merges=len(merges)-len(same),
                merged_local=sorted(merges), merged_physical=sorted(labels[q] for q in merges),
                decoder=len(q_to_slot), retained=len(kept), comparison=n-1,
                branch_lookback=dict(sorted(depth.items())))

def compare(original, template, folder):
    """Compare the reference tree/port counts without changing either file."""
    data = [(original/p).read_bytes().replace(b"\r\n",b"\n")
            for p in ("machine.tm","word.txt","selected.layout")]
    assert [sha256(x).hexdigest() for x in data] == [
        "41f8eae81a134c240661aacaffb3490ffb9ffcd77ac7f16da99614482dff1534",
        "55b4303ec31e5aef73da3d2d7e9437955efdc32c018d5f24866f8b2b6d5cb049",
        "ef91515cb58ac26a6b7197c066ffe34713c0b7f552fa17e43e8138d443060d23"]
    old,n = table(data[0])
    new,_ = table((folder/"machine.tm").read_bytes())
    words = data[1].decode("ascii").splitlines()
    assert n == 145 and sum(map(len,words)) == 165 and words[1:] == rows()[1:]
    result = structure(old,data[2],template,words)
    assert result["same_subtree_local"] == [6,7]
    assert result["branch_lookback"] == {0:264,1:49,2:21}
    kept = set(range(130)) - (set(range(70,111)) - {75,76,92,93})
    result["changed_retained_entries"] = sorted(
        k for k in old if k[0] in kept and old[k]!=new[k])
    return result


def audit(directory, template=None, other=False, steps=432506):
    def read(name):
        return (directory/name).read_bytes().replace(b"\r\n",b"\n")
    tm, word, layout = map(read,["machine.tm","word.txt","selected.layout"])
    hashes = [sha256(data).hexdigest() for data in (tm,word,layout)]
    assert word == ("\n".join(rows())+"\n").encode("ascii")
    assert hashes[1] == "5fd2f57e992774b406b3cce5e2ce0f492daab132c119ecdec5afbacbaf491337"
    if not other:
        assert hashes[0] == "e642c4c3c5e6473ecc0b6855578a36cccf3b4d2467642e6daa7f33e0218eacb9"
        assert hashes[2] == "9d19a48d4182b11f9a492676ca11142a073e714b4d46e133605b7d12358c643b"
    assert list(map(len,rows())) == [39,23,15,11,16,16,16,13]
    tr,n = table(tm)
    link = structure(tr,layout,template)
    tiles(tr)
    cut = (steps,*CURRENT[1:])
    boot = blank(tr,cut)
    init = first_epoch(rows(),cut[3])
    g = assemble(rows())
    coverage = check_routes(tr,n,g,cut,351)
    assert coverage["max_extra"] <= 2 and coverage["visits"] <= 3*3091
    supports = support_count(g,"RCSW")
    assert supports == support_count(g,"RCS") == 140156
    if not other:
        assert n == 145 and steps == 432506
        assert link["unique_program"] == 60 and link["unique_including_header"] == 61
        assert (link["left_slots"],link["right_slots"]) == (31,35)
        assert link["branch_lookback"] == {0:219,1:83}
        assert link["same_subtree_local"] == [6,7,9,23,32]
        assert link["distinct_subtree_merges"] == 10
        assert coverage == dict(phases=3091,visits=3125,return_25=2104,
                                return_26=986,max_span=351,max_extra=2,
                                dummy_L=30,dummy_C=2,dummy_O=3,halt=1,
                                sites=2104,addresses=1902)
        assert init == dict(header=993,min_first78=1732986632043,
                            F79=8875385371731,F80=8813841726141,
                            max_bits=693,nips=80,first_regular_cursor=2)
    return dict(states=n, tm_word_layout_sha256=hashes,
                letters=Counter("".join(rows())), structure=link,
                boot=boot, initial=init, routes=coverage,
                site_support_pairs=supports)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("folder",type=Path)
    parser.add_argument("--template",type=Path,
                        help="also compare against the pinned 130-state file")
    parser.add_argument("--compare",type=Path,
                        help="compare decoder counts with the original ZF145")
    parser.add_argument("--variant",action="store_true",
                        help="other decoder of this exact ordered word, same "
                             "port convention and 351-move phase budget")
    parser.add_argument("--steps",type=int,default=432506)
    args = parser.parse_args()
    result = audit(args.folder,args.template,args.variant,args.steps)
    if args.compare:
        result["original"] = compare(args.compare,args.template,args.folder)
    print(json.dumps(result,indent=2,sort_keys=True))
