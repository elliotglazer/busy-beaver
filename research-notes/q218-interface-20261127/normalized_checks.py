"""Test all eleven exact ordinary-G rules and the exceptional GEN substitution."""
from normalized_proof import annotation, normalized, transform, q
from random import Random


def main():
    rows = []
    append = lambda rid,a,d=():rows.append((rid,a,list(d)))
    for rid,heads in ((7,q.EQ_AXIOMS),(8,q.Q_AXIOMS)):
        for j,a in enumerate(heads):
            append(rid,a,[j])
    tall = (1<<73)+9
    x,y=q.Var(tall),q.Var(3)
    a = q.Eq(x,y)
    b = q.All(tall,q.Eq(x,x))
    c = q.Eq(y,y)
    append(0,q.Imp(a,q.Imp(b,a)))
    append(1,q.Imp(q.Imp(a,q.Imp(b,c)),q.Imp(q.Imp(a,b),q.Imp(a,c))))
    append(2,q.Imp(q.Imp(q.Imp(a,b),a),a))
    append(3,q.Imp(q.F,a))
    append(5,q.Imp(q.All(3,q.Imp(a,b)),q.Imp(q.All(3,a),q.All(3,b))))
    append(6,q.Imp(b,q.All(3,b)))
    # The y-containing term is legal because the inner binder hides all target occurrences.
    t = q.Add(y,q.Succ(q.Var(0)))
    hidden = q.All(3,q.Eq(y,y))
    body = q.Imp(q.Eq(x,x),hidden)
    updated = q.Imp(q.Eq(t,t),hidden)
    ui = q.Imp(q.All(tall,body),updated)
    add_ui = len(rows)
    append(4,ui,annotation(t))
    k = len(rows)
    append(0,q.Imp(ui,q.Imp(b,ui)))
    append(9,q.Imp(b,ui),[k,add_ui])
    base = len(rows)-1
    # Each original variable has free occurrences, shadowed occurrences, or both.
    for j in (tall,3,0,2,1):
        append(10,q.All(j,rows[base][1]),[base,j])
        base = len(rows)-1
    out,images,rename = transform(rows)
    assert set(r for r,_,_ in rows) == set(range(11))
    assert [out[images[i]][1] for i in range(13)] == list(q.EQ_AXIOMS)+list(q.Q_AXIOMS)
    assert all(out[images[i]][1] == normalized(a,rename) for i,(_,a,_) in enumerate(rows))
    assert max(rename.values()) < 6
    print(f"all eleven ordinary rules, {len(rows)} input rows -> {len(out)} accepted rows, all thirteen fixed heads identical")
    rng = Random(7284)
    for case in range(45):
        x = rng.randrange(10)
        j = rng.randrange(10)
        t = q.Add(q.Var(j),q.Mul(q.Var(27),q.Succ(q.Z)))
        inner = q.All(x,q.Eq(q.Var(x),q.Var(j)))
        aa = q.Imp(inner,q.Eq(q.Var(x),q.Var(j)))
        replacement = t if j == x else q.Var(j)
        dd = q.Imp(inner,q.Eq(t,replacement))
        f = q.Imp(q.All(x,aa),dd)
        hold = [(4,f,annotation(t)),(10,q.All(j,f),[0,j])]
        result,idx,rename=transform(hold)
        assert len(result) == 5 and idx == [0,4]
    print("45 mixed free-variable UI + GEN proofs pass the unchanged ordinary G checker")

if __name__ == "__main__":
    main()
