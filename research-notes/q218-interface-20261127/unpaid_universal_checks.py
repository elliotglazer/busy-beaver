"""Exact original GEN/V rows with unpaid universals, plus explicit valid UI/QK negative controls."""
from unpaid_universals import Objects,cover_vacuity,put_tree,obj,q,row_truth,stationary


def main():
    d = Objects()
    a = q.Eq(q.Var(7),q.Z)
    qa = q.All(0,a)
    qf = q.All(0,q.F)
    paid = {put_tree(d,obj(f))+1 for f in (q.F,a,qa,qf)}
    cover_vacuity(d,paid)
    family,final,bk=stationary(d,paid,0)
    models=list(family.values())
    k = q.Imp(q.F,q.Eq(q.Var(19),q.Var(23)))
    g = q.All(12,k)
    vp = q.Imp(a,qa)
    vu = q.Imp(k,q.All(13,k))
    rows = [(3,k,[]),(10,g,[0,12]),(6,vp,[]),(6,vu,[])]
    value = row_truth(d,paid,models,rows)
    assert all(all(v) for v in value)
    # Every paid and unpaid V theorem must remain true under additional actual bank models as well.
    positive = dict(models[0])
    positive[put_tree(d,obj(a))+1]=True
    positive[put_tree(d,obj(qa))+1]=True
    assert all(any(positive[abs(l)] == (l>0) for l in c) for c in final)
    assert all(all(v) for v in row_truth(d,paid,[positive],rows))
    print("four genuine EF/GEN/V rows remain true, including an unrepresented GEN and two V cases")
    bad_ui=q.Imp(q.All(17,q.F),q.F)
    bad_qk=q.Imp(q.All(0,q.Imp(a,q.F)),q.Imp(qa,qf))
    # Both are genuine axioms. Default-true alone cannot license omitting them.
    ui=row_truth(d,paid,models,[(4,bad_ui,[1,1])])
    mixed=row_truth(d,paid,[positive],[(5,bad_qk,[])])
    assert not all(ui[0]) and not all(mixed[0])
    print("an unpaid-source UI and a mixed QK each fail in an actual stationary model")
    broken={d.ids[("F",)]+1,put_tree(d,obj(qa))+1}
    try:
        cover_vacuity(d,broken)
    except ValueError:
        pass
    else:
        raise AssertionError("missing paid universal body accepted")
    print("incomplete paid-body closure rejected")

if __name__ == "__main__":
    main()
