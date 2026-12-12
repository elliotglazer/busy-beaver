"""Finite obligations for the pointed-adjunction table.

Checks the exact word and table against the pinned register graph.
The unbounded reductions in PROOF.md are paper arguments.
"""
from collections import Counter
from itertools import product
from make import build, parse, read_source, sha256
import argparse
import json


def formulas(word):
    # Symbolic propagation through the full postfix word, before any evaluation.
    def I(a,b): return ("I", a, b)
    def S(a): return ("+", a)
    def Q(i,a): return S(I(a,i))
    def M(i,d): return S(S(I(i,d)))
    reg = {"H": "v", "A": "c", "D": "u"}
    acc, stack, style = "t", [], ""
    for token in word[:-2]:
        if token in reg:
            stack.append(acc)
            acc = reg[token]
        elif token == "i":
            acc = S(acc)
        elif token == "C":
            acc = I(stack.pop(), acc)
        elif token == "R":
            assert not style and reg["D"] == "u" and reg["H"] == "v"
            reg["H"], reg["D"] = "h", 0
            style += "R"
        elif token == "X":
            assert style in ("R", "RX")
            reg["D"] = "j" if style == "R" else "d"
            style += "X"
        else:
            raise ValueError(token)
    assert word[-2:] == "GF" and style == "RXX"

    c,h,d = "c","h","d"
    O = I(I(I(c,"j"),d),I(I(d,c),I(h,c)))
    B = I(Q(d,Q(c,I(I(Q(d,c),h),h))),I(I(Q(d,Q(c,Q(d,h))),I(h,c)),c))
    assert stack == ["t", Q("u","v"), O, B]
    x,y,z,r = M(h,d), M(c,d), M(d,d), Q(c,h)
    L = I(I(I(y,x),I(I(I(z,x),y),c)),I(I(x,r),c))
    G = I(I(I(x,Q(c,x)),Q(c,I(Q(d,L),I(I(y,r),c)))),I(d,c))
    assert acc == G
    for X,Y,Z,R,C in product((False,True),repeat=5):
        point = {x:X,y:Y,z:Z,r:R,c:C}
        def ev(f):
            if f in point:
                return point[f]
            assert f[0] == "I"
            return (not ev(f[1])) or ev(f[2])
        valid = ev(L)
        retention, limit = (not Y or X), (not (X and R) or Y)
        if Z and retention and limit:
            assert valid
        if valid and not C:
            assert retention and limit
            if X == Z and R:
                assert Y
    return 32


def file_cells(pad, values):
    s = "1"*pad + "00" + "".join("1"*(u+1) + "0" for u in values)
    return {-i for i,b in enumerate(s,1) if b=="1"}


def boot(t):
    q, x, cells, touched = 0, 0, set(), set()
    for _ in range(11832):
        b = int(x in cells)
        touched.add((q,b))
        w, delta, q = t[q,b]
        (cells.add if w else cells.discard)(x)
        x += delta
    assert (q,x) == (57,-8)
    relative = {i-x+39 for i in cells}
    assert relative == file_cells(19, [9,0,3,0,0,0,0,0]) | set(range(39)) | set(range(41,47))
    return tuple(int(i in relative) for i in range(48)), touched


def exterior(t):
    # Exact schema used for the arbitrary-length file induction.
    rows = {2:((1,1,4),(0,-1,41)), 3:((0,1,27),(1,-1,4)),
            4:((0,1,7),(0,1,6)), 5:((1,1,26),(1,-1,2)),
            6:((0,1,5),(1,-1,6)), 7:((0,1,3),(1,1,7)),
            41:((1,-1,2),(1,-1,41))}
    for q in range(8,26):
        skip = {8:41,17:3}.get(q,q-1)
        rows[q] = ((0,-1,skip),(1,-1,q))
    touched = {(q,b) for q in rows for b in (0,1)} | {(26,1),(27,1)}
    for q in rows:
        assert (t[q,0],t[q,1]) == rows[q]
    for q in (26,27):
        assert t[q,1] == (1,1,q)
    # Diagnostic samples include a minimum block and a long block in every slot.
    samples = 0
    for pad in (19,37):
        for inp in [*product((0,1),repeat=8), (31,)*8]:
            for j, change in product(range(8),(-1,1)):
                q, h = (9 if change>0 else 18)+j, 0
                out = list(inp)
                ok = out[j]+change>=0
                if ok:
                    out[j] += change
                cells = file_cells(pad,inp) | {0}
                for _ in range(10000):
                    b = int(h in cells)
                    w, d, q = t[q,b]
                    (cells.add if w else cells.discard)(h)
                    h += d
                    assert h<=0
                    if h==0:
                        break
                assert h==0 and q == (26 if ok else 27)
                assert cells == file_cells(pad+int(ok),out)|{0}
                samples += 1
    return touched,samples


def closure(t, n, program, initial):
    skip = {}
    for pc in range(len(program)):
        j = pc
        for _ in program:
            assert 0<=j<len(program)
            if program[j][0]!="j":
                skip[pc] = j
                break
            j, = program[j][2]
        else:
            raise AssertionError("nonterminating jump chain")
    touched, times = set(), []
    def sweep(q,h,strip,inward):
        strip = list(strip)
        for k in range(1,513):
            s = strip[h]
            touched.add((q,s))
            strip[h], delta, q = t[q,s]
            h += delta
            assert 0<=h<48
            if ((q,h)==(57,39) if inward else q==n or h==0):
                times.append(k)
                return q,tuple(strip)
        raise AssertionError("controller leg did not terminate")
    todo = [(skip[21], initial)]
    discovered = set(todo)
    histogram = Counter()
    for pc,view in todo:
        op,r,targets = program[pc]
        histogram[op] += 1
        q,view1 = sweep(57,39,view,False)
        if op == "h":
            assert q==n and not targets
            continue
        assert op in ("i","d") and 1<=r<=8
        assert len(targets) == (1 if op=="i" else 2)
        offset = (None,2,0,4,5,6,7,1,3)[r]
        assert q == (9 if op=="i" else 18) + offset and view1[0]==1
        for k,target in enumerate(targets):
            _,view2 = sweep(26+k,0,view1,True)
            child = (skip[target],view2)
            if child not in discovered:
                todo.append(child)
                discovered.add(child)
                assert len(discovered)<8192
    assert {i for i,b in discovered}==set(skip.values())
    assert histogram["h"]==1
    return touched, dict(pairs=len(discovered), operations=histogram,
                         legs=len(times), longest=max(times), moves=sum(times))


def verify(path):
    n,raw,word = build(path)
    t = parse(raw,n)
    halt = [(q,b,w,d) for (q,b),(w,d,r) in t.items() if r==n]
    assert halt == [(71,0,0,-1)]
    env = {}
    # Read only the pinned LF-normalized Python source in make.PINS.
    exec(compile(read_source(path,"arithmetic.py"),"arithmetic.py","exec"),env)
    prog = env["program"](word,0)
    init,start = boot(t)
    fixed,samples = exterior(t)
    moving,report = closure(t,n,prog,init)
    assert fixed|start|moving == set(t)
    rejected = 0
    for q,b in [(i,j) for i in range(n-9,n) for j in range(2)] + [(126,0)]:
        assert (q,b) in moving
        try:
            closure(t|{(q,b):(b,1,q)},n,prog,init)
        except (AssertionError, KeyError):
            rejected += 1
        else:
            raise AssertionError(("surviving altered arm",q,b))
    try:
        closure(t,n,env["program"](word,1),init)
    except (AssertionError,KeyError):
        rejected += 1
    else:
        raise AssertionError("surviving altered program")
    return dict(states=n, sha256=sha256(raw).hexdigest(), symbols=len(word),
                arithmetic_rows=len(prog), matrix_cases=formulas(word),
                exterior_samples=samples, negative_tests=rejected, **report)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--donor")
    print(json.dumps(verify(parser.parse_args().donor),indent=2))
