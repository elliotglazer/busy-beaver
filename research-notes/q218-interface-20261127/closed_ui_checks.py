"""Checks of whole UI rows and of the closed-term macro on a shared squaring DAG."""
from closed_ui import ClosedUI, ClosedWork, target_of
from closed_macro import closed_step, expand, search_closed
from general_ui_checks import sample
from random import Random
from object_chart_checks import find
from horn import obj, q


def verify(formula,term):
    work = ClosedUI(formula,term).build()
    domain,cert,end = expand(work.path)
    assert end == (work.state,work.flags)
    expected = target_of(formula,term)
    assert cert[-1][1] == ("Th",find(domain,obj(expected)))
    tokens = q.tokens(term)
    row = 4,expected,[len(tokens),*tokens]
    assert q.check_fields(q.proof_fields([row]),require_refutation=False)["rows"] == 1
    return len(work.path),len(cert),work.delta_peak,work.slots


def main():
    rng = Random(1742)
    t = q.Mul(q.Succ(q.Z),q.Add(q.Z,q.Succ(q.Z)))
    for j in range(36):
        verify(sample(rng,3),(q.Z,q.Succ(q.Z),t)[j%3])
    print("36 arbitrary ordinary-G UI endpoints and expanded original Horn certificates passed")
    a = q.All(13,q.Eq(q.Var(0),q.Var(13)))
    for h in range(7):
        if h in (0,2,4,6):
            print("balanced",h,verify(a,t))
        a = q.Imp(a,a)
    w = ClosedWork()
    x,z = w.new("O"),w.new("Z")
    current = w.new("S",z)
    current = w.new("S",current)
    w.trim({x,current},set())
    for _ in range(64):
        current = w.new("M",current,current)
        w.trim({x,current},set())
    w.closed_nt(x,current)
    d,rows,_ = expand(w.path)
    assert len(rows) == 67
    assert rows[-1][1][0] == "NT"
    print("64 shared squares, 67 original NT rows,",len(w.path),"actions,",w.delta_peak,"bits")
    v = w.new("V",x)
    assert closed_step((w.state,w.flags),("nt_closed",w.objects.index(x),w.objects.index(v))) is None
    try:
        ClosedUI(q.F,q.Var(1))
    except ValueError:
        pass
    else:
        raise AssertionError("open term accepted")
    assert search_closed(10)[0] is None
    print("open-term negative controls and capped search passed")


if __name__ == "__main__":
    main()
