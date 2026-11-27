"""Original semantic boundary: every unpaid GEN has a countermodel for its premise."""
from itertools import product
from random import Random
from elimination_models import family,one_model,satisfies
from elimination_phase import min_degree
from minor_completion import put_tree,Objects,obj,q


def main():
    rng = Random(2851)
    count = 0
    for n in range(1,7):
        paid = set(range(1,n+1))
        for _ in range(15):
            cs = set()
            for _ in range(2*n+1):
                support = rng.sample(sorted(paid),rng.randint(1,min(n,3)))
                cs.add(tuple(sorted(j if rng.randrange(2) else -j for j in support)))
            order = min_degree(paid,cs)
            truth = [dict(zip(sorted(paid),v)) for v in product([False,True],repeat=n)]
            for nope in [None,*sorted(paid)]:
                result = one_model(cs,order,nope)
                exists = any(all(satisfies(c,v) for c in cs) and (nope is None or not v[nope]) for v in truth)
                assert (result is not None) == exists
                if result is not None:
                    assert all(satisfies(c,result) for c in cs)
                    assert nope is None or not result[nope]
                count += 1
    d = Objects()
    a = q.Eq(q.Var(5),q.Z)
    b = q.Eq(q.Var(6),q.Z)
    forms = [q.F,a,b,q.All(5,a),q.All(6,b),q.Imp(a,b)]
    selected = {put_tree(d,obj(f))+1 for f in forms}
    models,seeds = family(d,3,selected)
    for j in (put_tree(d,obj(a))+1,put_tree(d,obj(b))+1):
        assert not models[j][j]
    assert all(all(satisfies(c,v) for c in seeds) for v in models.values())
    print(count,"complete Boolean comparisons; stationary family has",len(models),"checked assignments")

if __name__ == "__main__":
    main()
