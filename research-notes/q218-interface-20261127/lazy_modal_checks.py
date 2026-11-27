"""Reachable-frame, original proof, and four-theorem identity controls."""
from itertools import product
from clause_checks import apply_two, replace_var
from clause_hilbert import Hilbert, R
from lazy_modal import deduct_many, lazy_phase
from minor_completion import put_tree,Objects,obj,q
from live_interface import check_proof
from seeded_bank import compute_seed


def many_boxes(n):
    d=Objects()
    forms=[q.F]
    for i in range(n):
        a=q.Eq(q.Var(0),q.Var(i+1))
        forms.extend((a,q.All(0,a)))
    paid={put_tree(d,obj(f))+1 for f in forms}
    _,no,frame,stats=lazy_phase(d,paid,0,3*n)
    assert no is None and frame is not None and len(frame[0])==1
    assert stats["queries"]==n+1
    _,no,frame,capped=lazy_phase(d,paid,0,n)
    assert no is None and frame is None and capped["status"]=="query cap"
    print(n,"same-binder boxes",stats)


def projections(n):
    d=Objects()
    p=Hilbert(d)
    forms=[put_tree(d,obj(q.Eq(q.Var(i),q.Z))) for i in range(n)]
    a,b=forms[0],forms[-1]
    source=p.assume(a)
    link=p.emit(R["K"],p.I(a,p.I(b,a)))
    p.mp(link,source)
    p.assume(forms[n//2])
    for last in (False,True):
        sample=Hilbert(d,p.rows if last else p.rows[:3])
        block=deduct_many(sample,tuple(forms))
        target=sample.at(len(sample.rows)-1)
        for antecedent in reversed(forms):
            target=p.I(antecedent,target)
        assert check_proof(d,block.rows,("Th",target))
        print("simultaneous deduction",n,"assumptions",len(block.rows),"original rows")


def lift_test():
    d=Objects()
    u,v=q.Var(11),q.Var(12)
    a,b,c=q.Eq(u,v),q.Eq(v,u),q.Eq(q.Succ(v),q.Succ(u))
    apply_two(d,q.EQ_AXIOMS[1],u,v)
    apply_two(d,q.EQ_AXIOMS[3],v,u)
    qa,qc=q.All(11,a),q.All(11,c)
    target=q.Imp(qa,qc)
    paid={put_tree(d,obj(z))+1 for z in (q.F,a,b,c,qa,qc,target)}
    goal=put_tree(d,obj(target))
    out,row,frame,stats=lazy_phase(d,paid,2,30,goal)
    assert row is not None and frame is None and out.at(row)==goal and stats["lemmas"]>=1
    print("quantified equality transitivity",stats,len(out.rows),"original rows")


def identity_control():
    d=Objects()
    y,z,s=q.Var(7),q.Z,q.Succ(q.Z)
    a=q.Eq(y,z)
    def neg(phi):
        return q.Imp(phi,q.F)
    def ui(root,term):
        return q.Imp(root,replace_var(root[2],root[1],term))
    e0=q.Eq(z,z)
    es=q.Eq(s,z)
    fixed=[ui(q.EQ_AXIOMS[0],z),ui(q.Q_AXIOMS[0],z)]
    assert fixed[0][2]==e0 and fixed[1][2]==neg(es)
    heads=[e0,neg(es),ui(q.All(7,a),s),ui(q.All(7,neg(a)),z)]
    for f in fixed+heads:
        put_tree(d,obj(f))
    chart,theorems=compute_seed(d)
    assert all(put_tree(d,obj(f)) in theorems for f in heads)
    def one(form,values):
        if form[0]=="q":
            return one(form[2],values)
        if form[0]=="f":
            return False
        if form[0]=="e":
            return values[form]
        return not one(form[1],values) or one(form[2],values)
    for bits in product((False,True),repeat=3):
        val=dict(zip((a,e0,es),bits))
        assert not all(one(f,val) for f in heads)
    print("four ordinary Q theorem heads checked in",len(chart.rows),"chart rows; eight identity valuations rejected")


if __name__=="__main__":
    projections(1)
    projections(12)
    lift_test()
    many_boxes(24)
    identity_control()
