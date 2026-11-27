"""Compare Horn-backdoor search with truth tables, then replay actual original Q theorems."""
from itertools import combinations,product
from random import Random
from clause_checks import apply_two
from elimination_phase import min_degree,setup,width
from horn_backdoor import branch,cover,horn_phase,initial
from minor_completion import put_tree,Objects,obj,q


def clauses_test():
    rng = Random(2718)
    comparisons = 0
    for n in range(1,7):
        vs = set(range(1,n+1))
        for _ in range(10):
            cs=set()
            for _ in range(2*n):
                supp = rng.sample(sorted(vs),rng.randint(1,min(n,4)))
                cs.add(tuple(sorted(j if rng.randrange(2) else -j for j in supp)))
            bk=cover(cs)
            optimum = next(r for r in range(n+1) if any(
                all(sum(l>0 and l not in chosen for l in c) <= 1 for c in cs)
                for chosen in combinations(vs,r)))
            assert len(bk) <= 2*optimum
            for w in [None,*sorted(vs)]:
                found = None
                prefix=[] if w is None else [-w]
                for bits in product((False,True),repeat=len(bk)):
                    ls=prefix+[j if b else -j for j,b in zip(bk,bits)]
                    found,_,_=branch(cs,vs,ls)
                    if found is not None:
                        break
                actual = any((w is None or not v[w-1]) and
                    all(any(v[abs(l)-1] == (l>0) for l in c) for c in cs)
                    for v in product((False,True),repeat=n))
                assert (found is not None) == actual
                comparisons += 1
    print(comparisons,"full Boolean comparisons; deterministic cover never above twice optimum")


def transitive():
    d=Objects()
    u,v=q.Var(11),q.Var(12)
    a,b,c=q.Eq(u,v),q.Eq(v,u),q.Eq(q.Succ(v),q.Succ(u))
    apply_two(d,q.EQ_AXIOMS[1],u,v)
    apply_two(d,q.EQ_AXIOMS[3],v,u)
    t=q.Imp(a,c)
    g=q.All(0,t)
    paid={put_tree(d,obj(f))+1 for f in (q.F,a,b,c,t,g)}
    target=put_tree(d,obj(g))
    out,row,stats=horn_phase(d,paid,2,target)
    assert row is not None and out.at(row)==target
    print("quantified transitivity via real Horn and branch proofs",stats,len(out.rows),"original rows")


def qk_family(n):
    d=Objects()
    atoms = [q.Eq(q.Var(i+8),q.Z) for i in range(n)]
    quant = [q.All(0,a) for a in atoms]
    active={put_tree(d,obj(q.F))+1,*(put_tree(d,obj(a))+1 for a in quant)}
    for i,a in enumerate(atoms):
        for j,b in enumerate(atoms):
            if i==j:
                continue
            quant_imp=q.All(0,q.Imp(a,b))
            put_tree(d,obj(q.Imp(quant_imp,q.Imp(quant[i],quant[j]))))
            active.add(put_tree(d,obj(quant_imp))+1)
    _,seeds,_,_=initial(d,active)
    assert not cover(seeds)
    out,r,stats=horn_phase(d,active,0)
    assert r is None and stats["backdoor"] == 0
    _,db,paid,_=setup(d)
    w=width(paid,db.index,min_degree(paid,db.index))
    assert w>=n-1
    print(n,"QK bodies,",len(active),"active IDs; full gate width",w,"direct-clause backdoor zero")

if __name__ == "__main__":
    clauses_test()
    transitive()
    for n in (3,5,8):
        qk_family(n)
