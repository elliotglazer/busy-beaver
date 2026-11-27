"""Derive a schedule from the principal object solution while keeping terminal False pinned."""
from live_interface import replay
from object_chart import Closure, Objects
from schedule_compiler import schedule_graph
from solution_fragment import solution_fragment


def compact_schedule(ground_rows, require_terminal=True):
    skeleton = [(rid, refs) for rid, _, refs in ground_rows]
    word, end = solution_fragment(skeleton, terminal=require_terminal)
    domain = Objects()
    if domain.add_word(word) is None:
        raise AssertionError("solver exported an invalid object DAG")
    chart = Closure(domain).run()
    proof = chart.proof(end)
    if proof is None:
        raise AssertionError("reconstructed unifier solution lost its proof")
    path, peak = schedule_graph(domain, proof, require_terminal)
    return path, peak, len(domain.nodes), len(proof)


def main():
    from interface_checks import alternating
    from schedule_compiler import ordinary_fixture
    from object_phase import compare_erased
    from horn import q
    peaks = []
    for k in (8,32,64):
        a = alternating(k)
        p = q.Imp(q.F,a)
        result = q.Imp(q.F,p)
        d, ground = ordinary_fixture([(3,p,[]),(0,q.Imp(p,result),[]),(9,result,[1,0])])
        path, peak, count, length = compact_schedule(ground, False)
        _, rebuilt, _ = replay(path)
        assert compare_erased(rebuilt,False,1_000_000)[0]
        assert not compare_erased(rebuilt,True,1_000_000)[0]
        peaks.append(peak)
        print(f"{k} original binders -> {count} solution objects, {length} Horn rows, "
              f"{len(path)} actions, {peak} peak bits")
    assert len(set(peaks)) == 1


if __name__ == "__main__":
    main()
