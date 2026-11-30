"""Check the finite numeric modal skeleton for the pinned pure matrix.

Ordinary pure equality congruence, off-diagonal Eq-to-Indisc and ordinary
specialization of progressivity are the explicit donor interfaces. The script
checks the remaining modal hypothesis, eigenlabel and witness bookkeeping.
"""
from pathlib import Path
import runpy

here=Path(__file__).resolve().parent
matrix=runpy.run_path(str(here/'wf332.py'))
G=runpy.run_path(str(here/'check-frame.py'))
T,A,E,M,I,F=map(G.get,['T','A','E','M','I','F'])
hyp,prop,discharge,gen,lift,ee,wit,forward,J,cut=map(G.get,
    ['hyp','prop','discharge','gen','lift','exists_elim','witness','forward','Judgement','cut'])
P=lambda n:T('pure',n);C=('progressive',)
# The integer denoted by p need not be expanded; all operations below need
# only distinctness and the verified bound p>=1489.
p='matrix code';w,z=1390,1391
source3=3
base=matrix['all_labels']-{source3}
def supp(f):
    if f==F:return set()
    op,*t=f
    if op=='pure':return base|{t[0]}
    if op=='progressive':return base|{1392,1393}
    if op=='mem':return set(t)
    if op=='eq':return {1,*t} # R332 closed guard licenses every spare other name
    if op=='imp':return supp(t[0])|supp(t[1])
    if op=='all':return {t[0]}|supp(t[1])
    raise ValueError(f)
gen.__globals__['support']=supp
def transported(j,edge,old,new):
    assert edge.result in (E(old,new),E(new,old)) and j.result==P(old) and old!=new
    # E(old,new) -> X(old,new), then pure substitution on the compiled P.
    return J(j.assumptions|edge.assumptions,P(new))
def in_other_column(j,edge):
    assert j.result==M(w,z) and edge.result==E(3,z)
    # Both columns have the same incoming membership profile, by donor eq_ceq.
    return J(j.assumptions|edge.assumptions,M(w,3))

L=A(3,I(M(3,p),P(3))); H=A(p,I(E(3,p),L))
# At a slot-3 witness for w, the membership premise of L follows by head3.
Ew=hyp(E(w,3)); mw=hyp(M(w,p)); step=forward(Ew,mw,0)
at_w=transported(prop(P(3),step,hyp(L[2])),Ew,3,w)
box=lift(3,discharge(Ew.result,at_w),gen(3,mw),hyp(L))
local=discharge(mw.result,discharge(L,ee(3,box,wit(w,3))))
assert not local.assumptions
# A holder receives each child of the original object via head4.
m3=hyp(M(w,3)); eholder=hyp(E(3,p)); mp=forward(eholder,m3,1)
end=prop(P(w),local,mp,hyp(H[2]),eholder)
box=lift(p,discharge(eholder.result,end),gen(p,m3),hyp(H))
child=ee(p,box,wit(3,p))
children=gen(w,discharge(m3.result,child))
assert children.result==A(w,I(M(w,3),P(w))) and children.assumptions==frozenset([H])
# Translate membership of the high z-copy to membership in the original slot.
# This use of E(3,z) is outside the low binders. Its required vacuity is only at w.
e3z=hyp(E(3,z)); mhi=hyp(M(w,z)); low=in_other_column(mhi,e3z)
pw=prop(P(w),low,hyp(children.result[2]))
high=lift(w,discharge(mhi.result,pw),gen(w,e3z),children)
assert high.result==A(w,I(M(w,z),P(w)))
cz=J(frozenset([C]),I(high.result,P(z))) # ordinary high-name pure specialization
at3=transported(prop(P(z),cz,high),e3z,z,3)
box=gen(z,discharge(e3z.result,at3)); endpoint=ee(z,box,wit(3,z))
theorem=discharge(C,gen(3,discharge(H,endpoint)))
assert theorem==J(frozenset(),I(C,A(3,I(H,P(3)))))
print('Derived ordinary-progressive -> exact native holder-progress, with every modal side condition checked.')
