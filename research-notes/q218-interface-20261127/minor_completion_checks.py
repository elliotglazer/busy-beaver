"""Exercise unrestricted minor-only completion on a real ordinary proof with a missing UI tail."""
from minor_completion import Closure, Objects, complete_minor_pool, obj, put_tree, q
from normalized_proof import annotation


def fixture(depth):
    rows = []
    def add(k,f,ann=()):
        rows.append((k,f,list(ann)))
        return len(rows)-1
    one,x = q.Succ(q.Z),q.Var(0)
    a,b = q.Eq(x,x),q.Eq(one,one)
    eq0 = q.EQ_AXIOMS[0]
    e = add(7,eq0,[0])
    ui_a = add(4,q.Imp(eq0,a),annotation(x))
    prev = add(9,a,[ui_a,e])
    shape = a
    for _ in range(depth):
        value = q.Imp(a,shape)
        k = add(0,q.Imp(shape,value))
        prev = add(9,value,[k,prev])
        shape = value
    quantified = q.All(0,shape)
    g = add(10,quantified,[prev,0])
    result = b
    for _ in range(depth):
        result = q.Imp(b,result)
    ui = add(4,q.Imp(quantified,result),annotation(one))
    major = add(9,result,[ui,g])
    ui_b = add(4,q.Imp(eq0,b),annotation(one))
    minor = add(9,b,[ui_b,e])
    tail = result
    for _ in range(depth):
        tail = tail[2]
        major = add(9,tail,[major,minor])
    assert major == len(rows)-1
    return rows,result


def main():
    rows,result = fixture(4)
    assert q.check_fields(q.proof_fields(rows),require_refutation=False)["rows"] == len(rows)
    live = {len(rows)-1}
    for j in reversed(range(len(rows))):
        if j in live:
            rid,_,ann = rows[j]
            if rid == 9:
                live.update(ann)
            elif rid == 10:
                live.add(ann[0])
    d = Objects()
    put_tree(d,obj(q.Z))
    end = put_tree(d,obj(rows[-1][1]))
    for j in live:
        rid,_,refs = rows[j]
        if rid == 9:
            put_tree(d,obj(rows[refs[1]][1]))
    # Read canonical values without mutating D.
    def lookup(tree):
        child = [lookup(c) for c in tree[1:]]
        return d.ids.get((tree[0],*child))
    assert lookup(obj(result)) is None
    n = len(d.nodes)
    complete_minor_pool(d)
    assert lookup(obj(result)) is not None
    assert all(lookup(obj(rows[i][1])) is not None for i in live)
    chart = Closure(d).run()
    assert all(("Th",lookup(obj(rows[i][1]))) in chart.derived for i in live)
    assert chart.proof(("Th",end))
    print(len(rows),"ordinary rows,",len(live),"live;",n,"minor pool nodes ->",len(d.nodes),
          "completed nodes;",len(chart.rows),"ground rows; all live conclusions recovered")
    # Capture must be rejected even when the projected target is a structurally valid tree.
    from minor_completion import frozen_types, substituted
    demo = Objects()
    aa = q.All(7,q.Eq(q.Var(0),q.Var(7)))
    ar=put_tree(demo,obj(aa)); t=put_tree(demo,obj(q.Var(7))); x=demo.ids[("O",)]
    n0=list(demo.nodes)
    sorts,fv=frozen_types(n0)
    assert substituted(demo,n0,sorts,fv,x,t)[ar] is None
    print("missing four-implication UI target generated; active capture rejected")

if __name__ == "__main__":
    main()
