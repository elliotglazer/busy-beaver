"""Check projection against all assignments and recheck the ordinary-Q proof of a quantified goal."""
from itertools import product
from random import Random
from clause_checks import apply_two
from clause_hilbert import extract
from elimination_phase import ProofClauses, eliminate, min_degree, project, width
from minor_completion import put_tree,Objects,obj,q


def boolean_checks():
    rng = Random(4721)
    trials = 0
    for k in range(1,7):
        vs = set(range(1,k+1))
        for _ in range(18):
            db = ProofClauses()
            for _ in range(2*k+1):
                ids = rng.sample(sorted(vs),rng.randint(1,min(k,3)))
                clause = tuple(sorted(x if rng.randrange(2) else -x for x in ids))
                db.add(clause,"fixture")
            seeds = dict(db.index)
            order = min_degree(vs,seeds)
            w = width(vs,seeds,order)
            models = [v for v in product((False,True),repeat=k)
                      if all(any(v[abs(x)-1] == (x>0) for x in cl) for cl in seeds)]
            for j in [None,*sorted(vs)]:
                if j is not None:
                    later = tuple(x for x in order if x != j)+(j,)
                    assert width(vs,seeds,later) <= w+1
                empty,unit,peak = project(db,seeds,order,j)
                assert (empty is not None) == (not models)
                if j is not None and models:
                    assert (unit is not None) == all(v[j-1] for v in models)
                assert peak <= w+2
                trials += 1
    print(trials,"exhaustive truth-table comparisons for variable elimination and postponed queries")


def ordinary_case():
    d = Objects()
    u,v = q.Var(11),q.Var(12)
    a,b,c = q.Eq(u,v),q.Eq(v,u),q.Eq(q.Succ(v),q.Succ(u))
    psi = apply_two(d,q.EQ_AXIOMS[1],u,v)
    chi = apply_two(d,q.EQ_AXIOMS[3],v,u)
    target = q.Imp(a,c)
    conclusion = q.All(0,target)
    active = {put_tree(d,obj(f))+1 for f in (q.F,a,b,c,psi,chi,target,conclusion)}
    goal = put_tree(d,obj(conclusion))
    chart,rows,end,stats = eliminate(d,3,goal,active)
    assert ("Th",goal) not in chart.derived and end is not None
    ground,proof,live = extract(d,chart,rows,end)
    assert proof[-1][1] == ("Th",goal)
    print("quantified transitive implication:",stats,live,"live clauses,",len(proof),"checked original Horn rows")
    _,_,end,small = eliminate(d,0,goal,active)
    assert end is None and small["status"] == "width exceeded"


def deep(k):
    d = Objects()
    term = q.Z
    for j in range(1,k+1):
        term = q.Add(term,q.Var(j))
    equality = q.Eq(term,term)
    vals = [q.F,q.EQ_AXIOMS[0],q.Imp(q.EQ_AXIOMS[0],equality),equality]
    for j in range(1,k+1):
        vals.append(q.All(j,vals[-1]))
    active = {put_tree(d,obj(f))+1 for f in vals}
    end = put_tree(d,obj(vals[-1]))
    chart,rs,i,stats = eliminate(d,2,end,active)
    assert i is not None and stats["width"] == 2
    print(k,"nonvacuous universal levels with induced width",stats["width"],"and",len(active),"active formula IDs")


if __name__ == "__main__":
    boolean_checks()
    ordinary_case()
    for k in (4,16,64):
        deep(k)
