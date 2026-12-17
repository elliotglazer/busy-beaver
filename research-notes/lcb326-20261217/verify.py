#!/usr/bin/env python3
"""Reconstruct and check LCB326. Python >=3.10, standard library only.

The physical replay below does not import the search program or its virtual
machine simulator. It reads the actual two-symbol actions in both tables.
All addresses, legal ports and both outcomes of every DEC are checked.
"""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run without -O. Assertions are the checks.")
home = Path(__file__).resolve().parent
args = argparse.ArgumentParser(description=__doc__)
args.add_argument("--emit", type=Path, help="also write regenerated tables in a new directory")
args = args.parse_args()

def digest(blob):
    return sha256(blob).hexdigest()

def load(name, sha):
    data = (home / name).read_bytes().replace(b"\r\n", b"\n")
    assert digest(data) == sha, name
    return data

def parse(raw):
    def action(token):
        if token == "---":
            return None
        assert re.fullmatch(r"[01][LR]\d+", token)
        return int(token[0]), (1 if token[1] == "R" else -1), int(token[2:])
    rows = [[action(x) for x in line.split()] for line in raw.decode("ascii").splitlines()]
    assert all(len(row) == 2 for row in rows)
    assert all(a is None or 0 <= a[2] < len(rows) for row in rows for a in row)
    return rows

raw = load("donor/berkeley-279.tm", "f9e2d777fe666c461d6369bba1c3ef53b0ba14fcbe48980e24982f75314dc8f2")
donor = parse(raw)
lean = load("donor/DecoderData.lean", "57d65442407bd8b57ae2eaabb9968b345002c2cbfa976cf7b504132ee7a845f7").decode()
layout = json.loads(load("layout.json", "51493bf24a19785fdf408c3108a49788801926113da3577d86ff95bfbde5f8e8"))
assert len(donor) == 279
pairs = {300+i: tuple(pair) for i, pair in enumerate(layout["pairs"])}
root = layout["root"]
assert len(pairs) == 154 and root == 453

# Layout labels below 300 refer to the pinned B279 tree, not TM states.
# -1 denotes a one-command fall-through. The order in pairs is left, right.
ports = {59:78, 60:97, 63:118, 67:51, 75:55, 77:83}
def arm(label, bit):
    if label == -1:
        assert bit == 1
        return 0, -1, 41
    if label == 52:
        return (0, -1, 113) if bit else (1, 1, 97)
    return bit, -1, ports[label]

rebuilt = [row[:] for row in donor[:172]]
for label, (left, right) in pairs.items():
    assert left < label and right < label
    ports[label] = len(rebuilt)
    rebuilt.append([arm(right, 0), arm(left, 1)])
assert rebuilt[170][1] == (1, -1, 172)
rebuilt[170][1] = arm(root, 1)

def sym(q):
    if q < 25:
        return chr(65+q)
    if q < 51:
        return chr(97+q-25)
    return "["+str(q)+"]"

def encode(table, tiny=False):
    def entry(a):
        if a is None:
            return "0RZ" if tiny else "---"
        w, direction, q = a
        return str(w) + ("L" if direction == -1 else "R") + (sym(q) if tiny else str(q))
    rows = [("" if tiny else " ").join(map(entry, row)) for row in table]
    return (("_" if tiny else "\n").join(rows) + "\n").encode("ascii")

tbl = encode(rebuilt)
tnf = encode(rebuilt, True)
assert tbl == load("machine.tbl", "1081850823e05ac04e431493b0a4bf2891e4171c34e2b2b7ecbe4ae209289940")
assert tnf == load("machine.tm", "4fcc8062a28b1cef7ed8b7f386bd8c01ed8a57ba256fdf3234fa222c93a521b3")
table = parse(tbl)
assert table == rebuilt
assert len(table) == 326
assert [(i, b) for i, row in enumerate(table) for b, a in enumerate(row) if a is None] == [(157,0)]
seen = {0}
todo = [0]
for q in todo:
    for a in table[q]:
        if a and a[2] not in seen:
            seen.add(a[2])
            todo.append(a[2])
assert seen == set(range(326))
assert [(i, b) for i in range(172) for b in range(2) if table[i][b] != donor[i][b]] == [(170,1)]
print("326 reachable working states, 651 ordinary arms, halt on (157,0)")
print("machine.tbl", digest(tbl))
print("machine.tm ", digest(tnf))
print("172 retained states, 154 new states, entry", table[170][1])

# Donor path list. It is only an address book. The semantic transcript is
# read from the table itself rather than taken from the node annotations.
source = {int(i): body for i, body in re.findall(r"^def node(\d+) : ProgramTree 9 := (.+)$", lean, re.M)}
assert len(source) == 285 and "def graph : ProgramTree 9 := node284" in lean
children = {}
for q, body in source.items():
    if body.startswith(".node "):
        count, a, b = map(int, re.findall(r"\d+", body))
        assert a < q and b < q
        children[q] = (a,b)
    else:
        assert body.startswith(".leaf ")
extra = {22:"10001001", 23:"1000101", 24:"10001011", 25:"100010111", 27:"10001"}
def locations(new):
    paths = []
    def visit(q, path):
        if q == 176 and new:
            q = root
        pair = pairs.get(q, children.get(q))
        if pair is None:
            assert q == -1 or q in source
            paths.append(path)
        else:
            visit(pair[0], path+"0")
            visit(pair[1], path+"1")
    visit(284, "")
    return [extra.get(i, p) for i,p in enumerate(paths)]

oldpaths, paths = locations(False), locations(True)
assert len(oldpaths) == 7332 and len(paths) == 9461
assert oldpaths[:40] == paths[:40] and oldpaths[4746:] == paths[6875:]
for pp, end in ((oldpaths,4746), (paths,6875)):
    assert [i for i,p in enumerate(pp) if p.startswith("101010010")] == list(range(40,end))
    assert pp[21] == "100000"
    assert len({p.rstrip("0") for p in pp}) == len(pp)
print("addresses", len(oldpaths), "->", len(paths), "longest", max(map(len, paths)))

ROOT = 141
GUARD = bytes((0,1,1,1,1,1,1,0))
# The selectors are in *logical* register order, using the donor permutation.
perm = [6,2,0,4,5,7,8,1,3]
I_PORT = [19,9,113,89,63,66,40,44,90]
D_PORT = [61,36,20,10,75,96,70,45,26]
inc = {I_PORT[j]:r for r,j in enumerate(perm)}
dec = {D_PORT[j]:r for r,j in enumerate(perm)}
assert not (set(inc) & set(dec))

# Local identities used in the proof of the unbounded unary-bank lemma.
# In this display "L" advances in printed order and "R" goes back.
assert I_PORT == [19,9,113,89,63,66,40,44,90]
assert D_PORT == [61,36,20,10,75,96,70,45,26]
rules = {
    60:"1L87 1L60", 87:"1R111 0L60", 112:"0R37 1L111",
    111:"0R125 0R126", 125:"0R112 1R125", 126:"0R64 1L126",
    64:"1R41 1L87",
}
for chain in [I_PORT[::-1]+[35,60], D_PORT[::-1]+[88,112]]:
    for q,n in zip(chain,chain[1:]):
        rules[q] = f"0L{n} 1L{q}"
for q,row in rules.items():
    assert tbl.splitlines()[q].decode() == row
print("unary bank: selector chains and return identities matched")

def startup(tt):
    ones = set()
    q = h = 0
    for step in range(72604):
        w, move, q = tt[q][int(h in ones)]
        (ones.add if w else ones.discard)(h)
        h += move
    assert (q,h) == (ROOT,-8)
    left = sum(1 << (h-p-1) for p in ones if p<h)
    right = sum(1 << (p-h) for p in ones if p>=h)
    assert (left,right) == (0x15D554FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF,0xFC)
    assert bytes(int(h+i in ones) for i in range(1,9)) == GUARD
    assert h not in ones and all(h-i in ones for i in range(1,181))
    phys = [0]*9
    for logical, j in enumerate(perm):
        phys[j] = int(logical == 0)*2
    bank = "0".join("1"*(1+k) for k in phys)
    assert "".join(str(int(h-i in ones)) for i in range(181,h-min(ones)+1)) == "00"+bank

for tt in donor,table:
    startup(tt)
print("both blank starts: 72604 steps, root 141, site 21, logical registers (2,0,0,0,0,0,0,0,0)")

def transcript(tt, pp, width):
    assert max(map(len,pp))+3 < width
    # Offset i points i cells left of the decoder root. Negative offsets
    # access the reversed eight-cell guard at the end of this bytearray.
    frames = [bytes(int(c=="0") for c in p)+b"\x01"*(width+1-len(p))+GUARD[::-1] for p in pp]
    index = {f:i for i,f in enumerate(frames)}
    assert len(index) == len(frames)
    for q in set(inc)|set(dec):
        assert tt[q][1] == (1,-1,q)
    for q in (41,37):
        assert tt[q][1] == (1,1,q)
    def leg(frame, q, pos):
        cells = bytearray(frame)
        for _ in range(8*width+512):
            assert -8 <= pos < width
            action = tt[q][cells[pos]]
            if action is None:
                return ("H",)
            cells[pos], direction, q = action
            pos -= direction
            if (q,pos) == (ROOT,0):
                return ("J", index[bytes(cells)])
            if pos == width:
                assert (q in inc or q in dec) and cells[width-1:width+1] == b"\x01\x01"
                return ("S", q, bytes(cells))
        raise AssertionError("leg did not end")
    events = []
    for frame in frames:
        event = leg(frame, ROOT, 0)
        if event[0] == "S":
            _,q,saved = event
            def back(entry):
                tag,pc = leg(saved,entry,width-1)
                assert tag == "J"
                return pc
            event = ("I",inc[q],back(41)) if q in inc else ("D",dec[q],back(41),back(37))
        events.append(event)
    return events

old = transcript(donor,oldpaths,112)
new = transcript(table,paths,112)
assert old == transcript(donor,oldpaths,180)
assert new == transcript(table,paths,180)
def change(pc):
    assert pc <= 40 or pc >= 4746
    return pc if pc <= 40 else pc+2129
def edge(e):
    if e[0]=="H":
        return e
    if e[0]=="J":
        return ("J",change(e[1]))
    return (*e[:2],*map(change,e[2:]))
for pc,e in enumerate(old):
    if not 40 <= pc < 4746:
        assert new[change(pc)] == edge(e)
print("cuts 112 and 180 agree on all sites, 2626 external instructions match under relocation")
print("decoder transcript",digest((json.dumps(new,separators=(',',':'))+'\n').encode()),dict(sorted(Counter(x[0] for x in new).items())))

# Each routine has exactly one permitted exit, its one-past-end PC.
def D(r,n,z):
    return ("D",r,n,z)
def A(r,n):
    return ("I",r,n)
push = [D(2,1,2),A(6,0),A(1,3),D(6,4,5),A(7,2),D(1,6,7),
        A(6,5),D(6,3,8),D(7,9,10),A(2,8)]
imp = [D(2,1,6),D(6,2,3),A(7,0),D(7,4,5),A(6,3),A(6,0),
       D(7,7,8),A(2,6),A(1,9),D(6,10,11),A(7,8),D(1,12,13),
       A(6,11),D(6,9,14),A(1,15),A(1,16),A(1,17),A(1,18),D(7,14,19)]
macros = {"p":push, "i":imp, "+":[A(1,1)], ".":[("J",1)]}
def read(events, stop):
    pc, operations = 40, []
    while pc < stop:
        valid = []
        for char,macro in macros.items():
            def shift(e):
                k = 1 if e[0] == "J" else 2
                return (*e[:k],*(pc+i for i in e[k:]))
            if events[pc:pc+len(macro)] == list(map(shift,macro)):
                valid.append(char)
        assert len(valid) == 1, (pc,valid)
        char = valid[0]
        operations.append(char)
        pc += len(macros[char])
    assert pc == stop
    raw = "".join(operations)
    print("emitter",stop-40,"sites",dict(sorted(Counter(raw).items())))
    return raw.replace(".","")

before, after = read(old,4746), read(new,6875)
assert Counter(before) == Counter(p=142,i=138,**{"+":597})
assert Counter(after) == Counter(p=209,i=205,**{"+":700})
assert len(after)==1114
print("semantic emitter word",digest(after.encode()))

# Sanity checks on the small arithmetic loops, supplementary to the
# all-input loop invariants in the paper.
def pair(x,y):
    return (x+y)*(x+y+1)//2+y
def local(routine,t,w):
    rs = [0,t,w,0,0,0,0,0,0]
    pc=0
    while pc < len(routine):
        kind,r,a,*b = routine[pc]
        if kind=="I":
            rs[r]+=1
            pc=a
        elif rs[r]:
            rs[r]-=1
            pc=a
        else:
            pc=b[0]
    assert pc==len(routine) and not any(rs[3:])
    return rs[1],rs[2]
for x in range(7):
    for y in range(7):
        assert local(push,x,y) == (0,pair(x,y))
        for w in range(5):
            assert local(imp,y,pair(x,w)) == (4*pair(y,x)+4,w)
print("arithmetic smoke tests: 49 pushes and 245 implication codes")

# Independent symbolic execution. An untagged integer denotes a literal.
# A node [a,b,m] represents 4*pair(b,a)+4+m. Nothing here evaluates
# a large Gödel number or assumes a particular input top or tail.
def recover(word):
    top = "input"
    stack = ["tail"]
    for char in word:
        if char == "p":
            stack.append(top)
            top = 0
        elif char == "i":
            assert len(stack)>2
            top = (stack.pop(),top,0)
        else:
            assert char == "+"
            if isinstance(top,int):
                top += 1
            else:
                a,b,tag = top
                assert tag < 3
                top = (a,b,tag+1)
    assert len(stack)==5 and stack[:2]==["tail","input"]
    def tree(val):
        if isinstance(val,int):
            assert val==2
            return ("F",)
        left,right,tag=val
        if tag==0:
            return ("I",tree(left),tree(right))
        assert isinstance(right,int)
        if tag==1:
            return ("Q",right,tree(left))
        assert isinstance(left,int) and left!=right
        return ("N" if tag==2 else "E",right,left)
    return tuple(tree(x) for x in stack[2:]+[top])

oldF = recover(before)
newF = recover(after)
assert oldF[:3]==newF[:3]

# These are the three schematic donor matrices with their exact labels.
def I(a,b):return ("I",a,b)
def Q(x,a):return ("Q",x,a)
def N(x,y):return ("N",x,y)
def E(x,y):return ("E",x,y)
F=("F",)
def Not(a):return a[1] if a[0]=="I" and a[2]==F else I(a,F)
def M(x,y):return Not(N(x,y))
def And(a,b,*c):
    return Not(I(a, Not(And(b,*c) if c else b)))
def iff(a,b):return And(I(a,b),I(b,a))
def Ex(x,a):return Not(Q(x,Not(a)))
def AllIn(x,y,a):return Q(x,I(M(x,y),a))
def SomeIn(x,y,a):return Ex(x,And(a,M(x,y)))

assert newF[:3] == (
    I(Q(2, iff(N(2,0),N(2,1))),Not(E(1,0))),
    I(Q(1,I(Q(3,I(M(3,1),N(3,0))),N(1,0))),N(1,0)),
    Ex(1,Q(3,iff(I(M(3,2),N(3,0)),N(3,1)))))

# A second specification uses distinct names throughout. Compare the real
# emitted tree under binders, so accidental capture by label reuse fails.
def scope(f,env=()):
    def idx(v):
        assert v in env, ("free",v)
        return env.index(v)
    match f:
        case ("F",):return f
        case ("N",a,b):return "N",idx(a),idx(b)
        case ("Q",a,b):return "Q",scope(b,(a,)+env)
        case ("I",a,b):return "I",scope(a,env),scope(b,env)
    raise AssertionError(f)

def specification():
    d,U,k,G,T,H,x,u,y,v,c,i,b,t,p,j,l,m,r = "d U k G T H x u y v c i b t p j l m r".split()
    def R(a,z):
        # There exist p in H and t in p with t outside G, a in p and z in t.
        return Ex(p,Ex(t,And(And(And(And(N(t,G),M(z,t)),M(p,H)),M(t,p)),M(a,p))))
    order = AllIn(j,d,AllIn(l,j,And(M(l,d),AllIn(m,l,M(m,j)))))
    preserve = AllIn(v,G,Q(y,I(R(y,v),I(M(y,x),M(v,u)))))
    good = AllIn(x,G,SomeIn(u,G,And(R(x,u),I(M(x,T),M(u,T)),preserve)))
    fixed = I(M(i,G),R(i,i))
    hit = SomeIn(r,U,And(M(r,c),M(i,r)))
    bound = And(M(c,k),M(k,d),AllIn(b,U,I(M(b,d),M(b,c))))
    test = SomeIn(c,d,And(AllIn(i,c,And(fixed,I(Not(hit),bound))),Not(R(c,c))))
    return Ex(d,And(Q(U,Ex(k,Q(G,Q(T,Ex(H,And(test,good)))))),order))

assert scope(newF[3]) == scope(specification())
assert all(int(v) in range(8) for v in re.findall(r"\d+",repr(newF)))
print("four formulas verified, same three initial matrices, closed separated pure final axiom")
# Separate end-to-end samples with a real unary bank. These runs neither
# stop at selector ports nor supply an artificial continuation.
def frame(pc, width, rs):
    symbols = paths[pc].ljust(width, "0").translate(str.maketrans("01","10"))
    symbols += "00"+"0".join("1"*(1+j) for j in rs)
    return {-i for i,c in enumerate(symbols) if c=="1"} | set(range(2,8))

def full(width, mode):
    counts=Counter()
    total=0
    for pc,op in enumerate(new):
        regs = ([0]*9 if mode==0 else [5,1,2,8,4,7,9,3,6] if mode==1
                else [(pc+3*r)%9 for r in range(9)])
        live=frame(pc,width,regs)
        q, h = ROOT, 0
        for steps in range(1,10001):
            a=table[q][int(h in live)]
            if a is None:
                assert (q,h in live)==(157,False)
                break
            value,move,q=a
            (live.add if value else live.discard)(h)
            h+=move
            if (q,h)==(ROOT,0):
                break
        else:
            raise AssertionError(("no return",pc))
        total+=steps
        if op[0]=="H":
            assert a is None
            counts["halt"]+=1
            continue
        assert a is not None and (q,h)==(ROOT,0)
        size=width
        if op[0]=="J":
            nxt=op[1]
            counts["jump"]+=1
        else:
            r=perm[op[1]]
            nxt=op[2]
            if op[0]=="I":
                regs[r]+=1
                size+=1
                counts["inc"]+=1
            elif regs[r]:
                regs[r]-=1
                size+=1
                counts["dec-positive"]+=1
            else:
                nxt=op[3]
                counts["dec-zero"]+=1
        assert live==frame(nxt,size,regs),("frame",mode,pc,op)
    print("full tape",width,total,dict(sorted(counts.items())))
for k,width in enumerate((181,182,239)):
    full(width,k)
print("PASS")
if args.emit:
    args.emit.mkdir()
    for name, data in [("machine.tbl",tbl),("machine.tm",tnf),("operations.txt",(after+"\n").encode()),
                       ("axioms.json",(json.dumps(newF,indent=1)+"\n").encode())]:
        (args.emit/name).write_bytes(data)
