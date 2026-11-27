"""A live six-row ordinary proof with a genuine GEN and two nonvacuous UI steps."""
from axiom_corpus import complete_axioms
from horn import num, obj, q
from object_chart import Closure, Objects, RULES, check_proof
from object_chart_checks import find, tree_word
from object_phase import compare_erased


def check():
    eq0 = q.EQ_AXIOMS[0]
    v, t = q.Var(4), q.Succ(q.Z)
    a, b = q.Eq(v, v), q.Eq(t, t)
    all_a = q.All(4, a)
    def ui(forall, target, term):
        toks = q.tokens(term)
        return 4, q.Imp(forall, target), [len(toks), *toks]
    rows = [(7, eq0, [0]), ui(eq0, a, v), (9, a, [1, 0]),
            (10, all_a, [2, 4]), ui(all_a, b, t), (9, b, [4, 3])]
    assert q.check_fields(q.proof_fields(rows), require_refutation=False)["rows"] == len(rows)
    # Supply only the three axiom formulas. Term annotations and row references are omitted.
    raw = Objects()
    raw.intern(("Z",))
    for rule, formula, _ in rows:
        if rule <= 8:
            raw.add_word(tree_word(obj(formula)))
    assert all(find(raw, obj(f)) >= 0 for _, f, _ in rows)
    fact = ("Th", find(raw, obj(b)))
    chart = Closure(raw).run()
    proof = chart.proof(fact)
    assert proof and check_proof(raw, proof, fact)
    names = [RULES[i][0] for i, _, _ in proof]
    assert "GEN" in names and names.count("UI") == 2 and names.count("MP") == 2
    prefix, prefix_steps = compare_erased(proof, False, 30_000_000)
    terminal, terminal_steps = compare_erased(proof, True, 30_000_000)
    assert prefix and not terminal
    print(f"{len(raw.nodes)} axiom subobjects, {len(proof)} Horn rows, "
          f"original verifier accepted prefix in {prefix_steps} steps and rejected terminal in {terminal_steps}")

    # Supply only schema fillers, then deterministically generate candidate head contexts.
    supplied = Objects()
    for tree in (num(0), num(4), obj(eq0[2]), obj(a), obj(b)):
        supplied.add_word(tree_word(tree))
    base_size = len(supplied.nodes)
    complete_axioms(supplied)
    assert all(find(supplied, obj(f)) >= 0 for _, f, _ in rows)
    recovered = Closure(supplied).run()
    end = ("Th", find(supplied, obj(b)))
    checked = recovered.proof(end)
    assert checked and check_proof(supplied, checked, end)
    assert recovered.proof(("Th", supplied.ids[("F",)])) is None
    print(f"{base_size} filler subobjects, {len(supplied.nodes)} after one-layer completion, "
          f"{len(checked)} Horn rows for S(0)=S(0)")


if __name__ == "__main__":
    check()
