"""A final-bank model and separate falsifying assignments for unpaid GEN bodies."""
from horn_models import stationary
from horn_backdoor import initial
from clause_checks import apply_two
from minor_completion import put_tree,Objects,obj,q


def main():
    d = Objects()
    u,v = q.Var(11),q.Var(12)
    a,b,c = q.Eq(u,v),q.Eq(v,u),q.Eq(q.Succ(v),q.Succ(u))
    apply_two(d,q.EQ_AXIOMS[1],u,v)
    apply_two(d,q.EQ_AXIOMS[3],v,u)
    target = q.Imp(a,c)
    earned,unpaid1,unpaid2 = q.All(0,target),q.All(11,a),q.All(12,b)
    active = {put_tree(d,obj(f))+1 for f in (q.F,a,b,c,target,earned,unpaid1,unpaid2)}
    _,start,_,_ = initial(d,active)
    g = put_tree(d,obj(earned))+1
    assert (g,) not in start
    family,final,bk = stationary(d,active,2)
    assert (g,) in final
    for j in [put_tree(d,obj(a))+1,put_tree(d,obj(b))+1]:
        assert not family[j][j]
    assert all(v[g] for v in family.values())
    print(len(family),"checked final-bank assignments, one newly earned GEN,",
          len(bk),"backdoor variables; all countermodels satisfy the final unit")
if __name__ == "__main__":
    main()
