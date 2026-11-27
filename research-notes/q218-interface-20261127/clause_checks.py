"""Actual width-three extension beyond the named-only chart, with original Horn proof replay."""
from clause_saturation import saturate
from clause_hilbert import extract
from minor_completion import put_tree,Objects,obj,q
from seeded_bank import compute_seed


def replace_var(tree,x,t):
    tag = tree[0]
    if tag == "v":
        return t if tree[1] == x else tree
    if tag == "q":
        return tree if tree[1] == x else q.All(tree[1],replace_var(tree[2],x,t))
    return (tag,*(replace_var(k,x,t) for k in tree[1:]))


def apply_two(d,root,left,right):
    for t in (left,right):
        assert root[0] == "q"
        target = replace_var(root[2],root[1],t)
        put_tree(d,obj(q.Imp(root,target)))
        root = target
    return root


def main():
    d = Objects()
    u,v = q.Var(11),q.Var(12)
    a,b,c = q.Eq(u,v),q.Eq(v,u),q.Eq(q.Succ(v),q.Succ(u))
    psi = apply_two(d,q.EQ_AXIOMS[1],u,v)
    chi = apply_two(d,q.EQ_AXIOMS[3],v,u)
    assert psi == q.Imp(a,b) and chi == q.Imp(b,c)
    goal = put_tree(d,obj(q.Imp(a,c)))
    chart,initial = compute_seed(d)
    assert put_tree(d,obj(psi)) in initial and put_tree(d,obj(chi)) in initial
    assert goal not in initial
    chart,rows,end = saturate(d,3,goal)
    assert end is not None
    ground,proof,live = extract(d,chart,rows,end)
    assert proof[-1][1] == ("Th",goal)
    print("transitive equality implication absent in D-only chart:",len(d.nodes),"paid identifiers,",
          len(rows),"width-three clauses,",live,"live,",len(proof),"checked original Horn rows")
    # Check the definite-GEN source path from a derived paid implication.
    gen = d.intern(("Q",d.ids[("O",)],goal))
    chart,rows,end = saturate(d,3,gen)
    assert end is not None and rows[end][1] == "gen"
    _,pr,uses = extract(d,chart,rows,end)
    assert pr[-1][1] == ("Th",gen)
    print("new GEN goal:",uses,"live clauses,",len(pr),"checked original rows")
    small = Objects()
    f = small.ids[("F",)]
    small.intern(("I",f,f))
    chi,rs,en = saturate(small,3)
    assert en is None
    print("complete small saturation gives",len(rs),"clauses and no False")

if __name__ == "__main__":
    main()
