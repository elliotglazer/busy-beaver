"""Exact ordinary-checker comparison for the shallow UI normal form."""
from random import Random
from shallow_ui_normal import annotation,labels,q,read_ast,relabel,same,shallow,substitute,transform
from minor_completion_checks import fixture


def check(rows):
    out,images,rmap,upper = transform(rows)
    assert all(same(out[images[i]][1],relabel(a,rmap)) for i,(_,a,_) in enumerate(rows))
    annotations = [read_ast(ann[1:],"t") for k,_,ann in out if k==4]
    assert all(shallow(t) for t in annotations)
    assert all(j < upper for t in annotations for j in labels(t))
    return len(rows),len(out),len(annotations),upper


def main():
    rng=Random(6397)
    for h in range(30):
        x = 3 if h%2 else (1<<73)+7
        y,z = 12,19
        # One active bound variable has a real occurrence in a legal matrix;
        # a conflicting y-binder elsewhere has no free x and cannot capture.
        t = q.Add(q.Var(y),q.Succ(q.Mul(q.Var(z),q.Z)))
        for k in range(h%4):
            t = (q.Mul if rng.randrange(2) else q.Add)(q.Succ(t),q.Var(k))
        b = q.Imp(q.All(y,q.Eq(q.Var(y),q.Var(y))),
                  q.All(31,q.Eq(q.Add(q.Var(x),q.Var(31)),q.Var(x))))
        head=q.Imp(q.All(x,b),substitute(b,x,t))
        khead=q.Imp(head,q.Imp(q.F,head))
        rows=[(4,head,annotation(t)),(0,khead,[]),
              (9,q.Imp(q.F,head),[1,0]),(10,q.All(y,q.Imp(q.F,head)),[2,y])]
        result=check(rows)
    rows,_=fixture(4)
    print("30 ordinary UI/MP/GEN proofs passed, final",result)
    print("20-row ordinary shared cut/GEN fixture",check(rows))
    # Vacuous huge terms in annotations can be erased or staged; either way all generated UI terms are shallow.
    t=q.Succ(q.Succ(q.Succ(q.Z)))
    print("vacuous",check([(4,q.Imp(q.All(0,q.F),q.F),annotation(t))]))
    # Every original fixed theorem stays byte-for-byte unchanged by the protected compaction.
    heads=[(k,a,[j]) for k,ls in ((7,q.EQ_AXIOMS),(8,q.Q_AXIOMS)) for j,a in enumerate(ls)]
    assert check(heads)[1]==13
    print("all thirteen rigid heads preserved")
    deep = q.Eq(q.Var(0),q.Var(0))
    for _ in range(1050):
        deep = q.All(18,deep)
    t = q.Succ(q.Succ(q.Z))
    print("1050 nested quantifiers",check([(4,q.Imp(q.All(0,deep),substitute(deep,0,t)),annotation(t))]))
    def reject(rows):
        try:
            transform(rows)
        except q.Invalid:
            return
        raise AssertionError("malformed ordinary proof accepted")
    body = q.All(7,q.Eq(q.Var(0),q.Var(7)))
    bad = q.Imp(q.All(0,body),q.All(7,q.Eq(q.Var(7),q.Var(7))))
    reject([(4,bad,annotation(q.Var(7)))])
    u = q.All(0,q.Eq(q.Var(0),q.Var(9)))
    reject([(6,q.Imp(u,q.All(9,u)),[])])
    malformed = [(7,q.EQ_AXIOMS[0],[0]),(10,q.All(6,q.EQ_AXIOMS[0]),[0,5])]
    reject(malformed)
    print("capturing leaf, vacancy collision, and mismatched GEN binder rejected")
if __name__ == "__main__":
    main()
