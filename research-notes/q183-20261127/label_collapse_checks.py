"""Exercise simultaneous identification of two separate binder names in a live G proof."""
from object_chart_checks import q


def returning_to_equality(binders, annotations):
    formula = q.EQ_AXIOMS[0]
    rows = [(7, formula, [0])]
    for x, term in zip(binders, annotations):
        quantified = q.All(x, formula)
        start = len(rows)
        tokens = q.tokens(term)
        rows.extend([
            (6, q.Imp(formula, quantified), []),
            (9, quantified, [start, start - 1]),
            (4, q.Imp(quantified, formula), [len(tokens), *tokens]),
            (9, formula, [start + 2, start + 1]),
        ])
    return rows


def check():
    original = returning_to_equality([19, 27], [q.Var(27), q.Var(19)])
    renamed = returning_to_equality([4, 4], [q.Z, q.Z])
    for rows in (original, renamed):
        result = q.check_code(q.encode_fields(q.proof_fields(rows)), require_refutation=False)
        assert result["rows"] == 9 and result["last_tokens"] == q.tokens(q.EQ_AXIOMS[0])
        live = {8}
        for i in reversed(range(9)):
            if i in live and rows[i][0] == 9:
                live.update(rows[i][2])
        assert live == set(range(9))
    print("Both nine-line live G proofs accepted after collapsing 19 and 27 to 4 and using vacuous UI term 0")


if __name__ == "__main__":
    check()
