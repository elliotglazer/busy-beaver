"""Check real QK lifting in the original rules and evaluate unpaid boxes on finite frames."""
from itertools import product
from modal_phase import modal_phase
from clause_checks import apply_two
from minor_completion import put_tree,Objects,obj,q
from horn import num


def transitive():
    d=Objects()
    u,v=q.Var(11),q.Var(12)
    a,b,c=q.Eq(u,v),q.Eq(v,u),q.Eq(q.Succ(v),q.Succ(u))
    apply_two(d,q.EQ_AXIOMS[1],u,v)
    apply_two(d,q.EQ_AXIOMS[3],v,u)
    qa,qc=q.All(11,a),q.All(11,c)
    target=q.Imp(qa,qc)
    paid={put_tree(d,obj(z))+1 for z in (q.F,a,b,c,qa,qc,target)}
    goal=put_tree(d,obj(target))
    out,row,frame,stats=modal_phase(d,paid,2,2,goal)
    assert row is not None and frame is None and out.at(row)==goal
    print("paid quantified transitive implication",stats,len(out.rows),"checked original rows")


def semantics(worlds,edges,d,form):
    if form[0]=="f":
        return [False]*len(worlds)
    if form[0]=="e":
        atom=put_tree(d,obj(form))+1
        return [v.get(atom,False) for v in worlds]
    if form[0]=="i":
        left,right=[semantics(worlds,edges,d,sub) for sub in form[1:]]
        return [not a or b for a,b in zip(left,right)]
    _,x,body=form
    j=put_tree(d,num(x))
    ch=semantics(worlds,edges,d,body)
    rel=edges.get(j,[()]*len(worlds))
    return [all(ch[k] for k in nbrs) for nbrs in rel]


def frame_checks():
    d=Objects()
    a,b=q.Eq(q.Var(0),q.Z),q.Eq(q.Var(1),q.Z)
    qa,qb,qf=(q.All(0,c) for c in (a,b,q.F))
    paid={put_tree(d,obj(z))+1 for z in (q.F,a,b,qa,qb,qf)}
    out,no,frame,stats=modal_phase(d,paid,1,3)
    assert no is None and frame is not None
    ww,edges=frame
    tests=0
    atoms=(a,b,q.F,q.Imp(a,b),qa,q.All(88,b),q.Imp(qb,qf))
    for x in (0,88):
        for left,right in product(atoms,repeat=2):
            ax=q.Imp(q.All(x,q.Imp(left,right)),q.Imp(q.All(x,left),q.All(x,right)))
            assert all(semantics(ww,edges,d,ax))
            tests+=1
        for phi in atoms:
            if all(semantics(ww,edges,d,phi)):
                assert all(semantics(ww,edges,d,q.All(x,phi)))
    for f in (qa,qb,qf):
        j=put_tree(d,obj(f))+1
        assert semantics(ww,edges,d,f)==[v[j] for v in ww]
    ui=q.Imp(q.All(88,q.F),q.F)
    assert not all(semantics(ww,edges,d,ui))
    print(len(ww),"final modal worlds,",tests,"unrestricted QK instances, all paid boxes matched;",
          "uncovered UI can fail")
    _,_,_,too=modal_phase(d,paid,1,2)
    assert too["status"]=="cap exceeded"

if __name__=="__main__":
    transitive()
    frame_checks()
