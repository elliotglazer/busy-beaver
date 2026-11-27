"""Measure actual cross-row retention and check original rule numbers after schedule replay."""
from interface_checks import alternating
from schedule_compiler import ordinary_fixture, schedule_graph
from live_interface import replay
from object_phase import compare_erased
from horn import q


def ui(univ, out, term):
    ts = q.tokens(term)
    return (4, q.Imp(univ, out), [len(ts), *ts])


def main():
    a0 = q.EQ_AXIOMS[0]
    v, t = q.Var(4), q.Succ(q.Z)
    a, b = q.Eq(v, v), q.Eq(t, t)
    all_a = q.All(4, a)
    ordinary = [(7, a0, [0]), ui(a0, a, v), (9, a, [1,0]),
                (10, all_a, [2,4]), ui(all_a, b, t), (9,b,[4,3])]
    dom, cert = ordinary_fixture(ordinary)
    path, peak = schedule_graph(dom,cert,False)
    _, proof, _ = replay(path)
    assert len(proof) == 10
    assert compare_erased(proof,False,10_000_000)[0] and not compare_erased(proof,True,10_000_000)[0]
    print(f"ordinary six-row UI/GEN proof compiled to {len(proof)} Horn rows, {len(path)} actions, {peak} peak bits")
    for k in (8,32,64):
        a = alternating(k)
        p = q.Imp(q.F,a)
        result = q.Imp(q.F,p)
        rows = [(3,p,[]),(0,q.Imp(p,result),[]),(9,result,[1,0])]
        dom, cert = ordinary_fixture(rows)
        path, peak = schedule_graph(dom,cert,False)
        assert len(replay(path)[1]) == 3
        print(f"{k} binders, {len(dom.nodes)} canonical nodes, {len(path)} actions, {peak} once-only peak bits")


if __name__ == "__main__":
    main()
