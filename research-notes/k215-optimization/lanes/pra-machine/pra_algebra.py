"""Finite ground conditional-equational presentation of PRA.

Reference checker/search, not a compiled binary Turing machine.
The equivalence proof is described in ../../research/pra-machine.txt.
Every natural number denotes a closed function-algebra term.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from math import isqrt
from pathlib import Path
from time import perf_counter
from pra_search import seq, unseq


def pair(a, b):
    s = a + b
    return s * (s + 1) // 2 + b


def unpair(n):
    s = (isqrt(8 * n + 1) - 1) // 2
    b = n - s * (s + 1) // 2
    return s - b, b


Z, S, L, R = 0, 1, 5, 9

def C(f, g): return 4 * pair(f, g)
def Rec(g, h): return 4 * pair(g, h) + 2
def P(f, g): return 4 * pair(f, g) + 3
OPS = (C, Rec, P)
I = P(L, R)
B = P(Z, I)
T = P(C(S, L), R)
def D(f): return P(L, P(f, R))
TARGET = (Z, C(S, Z))


def axiom(tag, f, g, h):
    """Eight universally quantified identities, instantiated at ground terms."""
    if tag == 0: return C(C(f, g), h), C(f, C(g, h))
    if tag == 1: return C(f, I), f
    if tag == 2: return C(Z, f), Z
    if tag == 3: return C(L, P(f, g)), f
    if tag == 4: return C(R, P(f, g)), g
    if tag == 5: return P(C(L, f), C(R, f)), f
    if tag == 6: return C(Rec(f, g), B), f
    if tag == 7: return C(Rec(f, g), T), C(g, D(Rec(f, g)))
    return None


def check_steps(steps):
    out = []
    for ins in steps:
        if not ins or any(not isinstance(x, int) or x < 0 for x in ins):
            return None
        tag = ins[0]
        eq = None
        def prior(i): return out[i] if i < len(out) else None
        if tag == 0 and len(ins) == 2:
            eq = ins[1], ins[1]
        elif tag == 1 and len(ins) == 5:
            eq = axiom(*ins[1:])
        elif tag == 2 and len(ins) == 2:
            a = prior(ins[1])
            if a is not None: eq = a[1], a[0]
        elif tag == 3 and len(ins) == 3:
            a, b = prior(ins[1]), prior(ins[2])
            if a is not None and b is not None and a[1] == b[0]:
                eq = a[0], b[1]
        elif tag == 4 and len(ins) == 4 and ins[1] < 3:
            a, b = prior(ins[2]), prior(ins[3])
            if a is not None and b is not None:
                op = OPS[ins[1]]
                eq = op(a[0], b[0]), op(a[1], b[1])
        elif tag == 5 and len(ins) == 6:
            i, j, f, g, h = ins[1:]
            if prior(i) == (C(f, B), g) and prior(j) == (C(f, T), C(h, D(f))):
                eq = f, Rec(g, h)
        if eq is None: return None
        out.append(eq)
    return out[-1] if out else None


def check_code(n):
    encoded = unseq(n)
    if encoded is None: return None
    steps = []
    for code in encoded:
        ins = unseq(code)
        if ins is None: return None
        steps.append(ins)
    return check_steps(steps)


def refutation(n): return check_code(n) == TARGET

def search(limit=None):
    n = 0
    while limit is None or n < limit:
        if refutation(n): return n
        n += 1
    return None


class Proof:
    def __init__(self): self.steps, self.eqs = [], []
    def emit(self, ins):
        self.steps.append(ins)
        eq = check_steps(self.steps)
        assert eq is not None, ins
        self.eqs.append(eq)
        return len(self.steps) - 1
    def refl(self, f): return self.emit([0, f])
    def ax(self, tag, f=Z, g=Z, h=Z): return self.emit([1, tag, f, g, h])
    def sym(self, i): return self.emit([2, i])
    def trans(self, i, j): return self.emit([3, i, j])
    def cong(self, op, i, j): return self.emit([4, op, i, j])
    def unique(self, i, j, f, g, h): return self.emit([5, i, j, f, g, h])
    def distro(self, f, g, h):
        """C(P(f,g),h)=P(C(f,h),C(g,h)), using only the 8 axioms."""
        q = C(P(f, g), h)
        l = self.trans(self.sym(self.ax(0, L, P(f, g), h)),
                       self.cong(0, self.ax(3, f, g), self.refl(h)))
        r = self.trans(self.sym(self.ax(0, R, P(f, g), h)),
                       self.cong(0, self.ax(4, f, g), self.refl(h)))
        return self.trans(self.sym(self.ax(5, q)), self.cong(2, l, r))
    def left_id(self, f):
        return self.trans(self.distro(L, R, f), self.ax(5, f))


def syntax_metrics():
    """Source expression costs only. They are NOT binary TM state counts."""
    class N:
        def __init__(self, op, *args): self.t = (op, *(x.t if isinstance(x, N) else x for x in args))
    def c(x,y): return N('C',x,y)
    def p(x,y): return N('P',x,y)
    def rec(x,y): return N('Rec',x,y)
    z,s,l,r,f,g,h = [N(v) for v in ('Z','S','L','R','f','g','h')]
    ident=p(l,r); base=p(z,ident); step=p(c(s,l),r)
    def d(x): return p(l,p(x,r))
    axes=[(c(c(f,g),h),c(f,c(g,h))), (c(f,ident),f), (c(z,f),z),
          (c(l,p(f,g)),f),(c(r,p(f,g)),g),(p(c(l,f),c(r,f)),f),
          (c(rec(f,g),base),f),(c(rec(f,g),step),c(g,d(rec(f,g))))]
    unique=[(c(f,base),g),(c(f,step),c(h,d(f))),(f,rec(g,h))]
    seen=set()
    def visit(t):
        seen.add(t)
        return 1+sum(visit(a) for a in t[1:] if isinstance(a,tuple))
    count=sum(visit(x.t) for eq in axes+unique for x in eq)
    return {'expanded_nodes_axioms_and_uniqueness':count, 'shared_nodes':len(seen),
            'compound_shared_nodes':sum(len(t)>1 for t in seen)}


def self_test():
    started=perf_counter()
    assert TARGET == (0,4)
    for a in range(30):
        for b in range(30): assert unpair(pair(a,b)) == (a,b)
    q=Proof()
    base=q.ax(2,B)
    step=q.trans(q.ax(2,T),q.sym(q.ax(2,D(Z))))
    u=q.unique(base,step,Z,Z,Z)
    q.sym(u)
    assert q.eqs[-1] == (Rec(Z,Z),Z)
    coded=seq([seq(s) for s in q.steps])
    assert check_code(coded)==q.eqs[-1]
    bad=[s[:] for s in q.steps]
    bad[u][2]=base
    assert check_steps(bad) is None
    assert not refutation(coded)
    p=Proof()
    p.distro(S,L,R)
    assert p.eqs[-1] == (C(P(S,L),R),P(C(S,R),C(L,R)))
    p.left_id(S)
    assert p.eqs[-1] == (C(I,S),S)
    assert check_code(seq([seq(s) for s in p.steps]))==p.eqs[-1]
    assert search(20000) is None
    return {'status':'PASS','presentation':'Finite ground conditional-equational PRA',
            'axioms':8,'function_constants':4,'binary_operators':3,'proof_tags':6,
            'uniqueness_premises':2,'target_numeric':[0,4],
            'variable_substitution':False,'arity_checker':False,
            'induction_test_steps':len(q.steps),'induction_test_code_bits':coded.bit_length(),
            'derived_cartesian_laws_steps':len(p.steps),'negative_controls':2,
            'bounded_search_codes':20000,'source_syntax_metrics':syntax_metrics(),
            'seconds':perf_counter()-started,
            'sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'literal_binary_tm':False,'state_count':None}


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--self-test',action='store_true')
    parser.add_argument('--search',action='store_true')
    parser.add_argument('--search-limit',type=int)
    args=parser.parse_args()
    if args.self_test: print(json.dumps(self_test(),indent=2))
    if args.search or args.search_limit is not None: print(search(args.search_limit))
