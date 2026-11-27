"""Finite diagnostics for the two-phase countermodel shape. The finite terminal
structure is NOT a K model; the K-seed lift is a separate general argument."""
from itertools import product
from pathlib import Path
import json
BASE=Path(__file__).parent
D=range(2);labels=range(3)
worlds=list(product(range(2),D,D,D));U=frozenset(worlds)
def succ(w,i):
    ans=set()
    for t in range(w[0],2):
        for d in D:
            v=list(w);v[0]=t;v[i+1]=d;ans.add(tuple(v))
    return ans
rels={(w,i):succ(w,i) for w in worlds for i in labels}
def box(i,A):return frozenset(w for w in worlds if rels[w,i]<=A)
def dia(i,A):return U-box(i,U-A)
def impl(A,B):return (U-A)|B
def eq(a,b):return frozenset(w for w in worlds if w[a+1]==w[b+1])
def mem(a,b):return frozenset(w for w in worlds if w[0]==1 and (w[a+1],w[b+1])==(0,1))
assert all(not mem(i,i) for i in labels)
for i in labels:
    assert all(w in rels[w,i] for w in worlds)
    for j in labels:
        assert all(set().union(*(rels[v,j] for v in rels[w,i]))==set().union(*(rels[v,i] for v in rels[w,j])) for w in worlds)
        assert dia(i,eq(i,j))==U
for a,b,d in product(labels,repeat=3):
    assert impl(eq(a,b),impl(mem(d,a),mem(d,b)))==U
    assert impl(eq(a,b),impl(mem(a,d),mem(b,d)))==U
    if d not in (a,b):
        assert impl(mem(a,b),box(d,mem(a,b)))==U
        assert impl(eq(a,b),box(d,eq(a,b)))==U
A=mem(0,1);B=impl(dia(2,box(2,A)),A)
bad=[w for w in worlds if w not in B]
assert (0,0,1,0) in bad and not mem(0,0)
# Every possible terminal witness can be reached directly from either phase.
for w in worlds:
    for i in labels:
        for d in D:
            terminal=list(w);terminal[0]=1;terminal[i+1]=d
            assert tuple(terminal) in rels[w,i]
r={'status':'TWO_PHASE_FRAME_DIAGNOSTICS_PASS','worlds':len(worlds),'labels':len(labels),'reflexive_and_pairwise_commuting':True,'rho1_rho3_rho5_and_guarded_atomic_vacuity':True,'F_false_everywhere':True,'rho6_failing_worlds':bad,'counterexample_matrix':'M(0,1)','counterexample_binder':2,'terminal_witness_lift_checked':True,'scope':'Checks the finite frame/atomic laws and B failure only. The full countermodel uses an ordinary infinite K/ZFC model at phase1; this finite terminal relation is not claimed to satisfy K.'}
(BASE/'rho6-to-T-two-phase.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
