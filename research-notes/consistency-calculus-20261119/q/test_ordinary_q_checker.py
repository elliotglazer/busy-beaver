"""Bounded fixtures and mutation checks; never constructs a Q refutation."""
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

import ordinary_q_checker as q


OUT = Path(__file__).resolve().parent
LEGACY = Path('C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/logical-basis/bb195-metatheory/ordinary-q-flat-verifier.py')


def ui(a, label, term, result):
    ts = q.tokens(term)
    return (4, q.Imp(q.All(label, a), result), [len(ts)] + ts)


def main():
    A = q.Eq(q.Z, q.Z)
    B = q.Not(q.Eq(q.Succ(q.Z), q.Z))
    C = q.All(3, q.Eq(q.Var(3), q.Var(3)))
    positives = {}
    for i, axiom in enumerate(q.EQ_AXIOMS): positives[f'equality_{i}'] = [(7, axiom, [i])]
    for i, axiom in enumerate(q.Q_AXIOMS): positives[f'Q_{i}'] = [(8, axiom, [i])]
    positives['K'] = [(0, q.Imp(A, q.Imp(B, A)), [])]
    positives['S'] = [(1, q.Imp(q.Imp(A, q.Imp(B, C)), q.Imp(q.Imp(A, B), q.Imp(A, C))), [])]
    positives['Peirce'] = [(2, q.Imp(q.Imp(q.Imp(A, B), A), A), [])]
    positives['EF'] = [(3, q.Imp(q.F, A), [])]
    positives['QK'] = [(5, q.Imp(q.All(0, q.Imp(A, B)), q.Imp(q.All(0, A), q.All(0, B))), [])]
    positives['vacuity'] = [(6, q.Imp(A, q.All(0, A)), [])]

    body = q.Eq(q.Add(q.Var(0), q.Z), q.Var(0))
    term = q.Succ(q.Z)
    inst = q.Eq(q.Add(term, q.Z), term)
    arithmetic = [(8, q.Q_AXIOMS[2], [2]), ui(body, 0, term, inst),
                  (9, inst, [1, 0]), (10, q.All(17, inst), [2, 17])]
    positives['addition_zero_instantiation_and_GEN'] = arithmetic

    body = q.Eq(q.Var(0), q.Var(0))
    inst = q.Eq(q.Var(7), q.Var(7))
    positives['free_theorem_generalization'] = [
        (7, q.EQ_AXIOMS[0], [0]), ui(body, 0, q.Var(7), inst),
        (9, inst, [1, 0]), (10, q.All(7, inst), [2, 7])]

    # The reused lemma A below contains a quantifier. MP is not rank-restricted.
    quantified = q.EQ_AXIOMS[0]
    identity = [
        (0, q.Imp(quantified, q.Imp(q.Imp(quantified, quantified), quantified)), []),
        (0, q.Imp(quantified, q.Imp(quantified, quantified)), []),
        (1, q.Imp(q.Imp(quantified, q.Imp(q.Imp(quantified, quantified), quantified)),
                  q.Imp(q.Imp(quantified, q.Imp(quantified, quantified)), q.Imp(quantified, quantified))), []),
        (9, q.Imp(q.Imp(quantified, q.Imp(quantified, quantified)), q.Imp(quantified, quantified)), [2, 0]),
        (9, q.Imp(quantified, quantified), [3, 1]),
        (7, quantified, [0]),
        (9, quantified, [4, 5]),
        (9, quantified, [4, 6]),
    ]
    positives['quantified_cut_and_shared_lemma'] = identity
    source = q.All(1, q.Eq(q.Var(0), q.Var(1)))
    target = q.All(1, q.Eq(q.Succ(q.Var(2)), q.Var(1)))
    positives['capture_free_nested_UI'] = [ui(source, 0, q.Succ(q.Var(2)), target)]
    shadow = q.All(0, q.Eq(q.Var(0), q.Var(0)))
    positives['shadowed_UI_unchanged'] = [ui(shadow, 0, q.Var(1), shadow)]
    vacuous = q.All(1, q.Eq(q.Var(2), q.Var(2)))
    positives['vacuous_UI_bound_label_in_term'] = [ui(vacuous, 0, q.Var(1), vacuous)]

    # Read-only, already reviewed legacy implementation supplies a bounded
    # cross-check only. The new checker does not import or invoke it.
    spec = importlib.util.spec_from_file_location('q_legacy_reference', LEGACY)
    legacy = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = legacy
    spec.loader.exec_module(legacy)
    positive_records = []
    for name, rows in positives.items():
        xs = q.proof_fields(rows)
        code = q.encode_fields(xs)
        assert q.decode_fields(code) == xs
        result = q.check_code(code, require_refutation=False)
        old = legacy.verify_fields(xs, require_refutation=False)
        assert result['rows'] == old['rows'] and result['rules'] == old['rules']
        assert not result['refutation']
        try:
            q.check_code(code)
        except q.Invalid as err:
            assert str(err) == 'last formula is not False'
        else:
            raise AssertionError('theorem prefix accepted as a refutation')
        positive_records.append({'name': name, 'rows': result['rows'],
                                 'code_bits': code.bit_length(), 'nodes': result['nodes']})

    bad_rows = {
        'K_repeated_formula_changed': [(0, q.Imp(A, q.Imp(B, B)), [])],
        'S_repeated_formula_changed': [(1, q.Imp(q.Imp(A, q.Imp(B, C)), q.Imp(q.Imp(A, B), q.Imp(B, C))), [])],
        'Peirce_conclusion_changed': [(2, q.Imp(q.Imp(q.Imp(A, B), A), B), [])],
        'EF_antecedent_is_not_false': [(3, q.Imp(A, B), [])],
        'UI_capture': [ui(source, 0, q.Var(1), q.All(1, q.Eq(q.Var(1), q.Var(1))))],
        'UI_shadow_changed': [ui(shadow, 0, q.Var(1), q.All(0, q.Eq(q.Var(1), q.Var(1))))],
        'UI_implicit_alpha_rename': [ui(source, 0, q.Succ(q.Var(2)), q.All(8, q.Eq(q.Succ(q.Var(2)), q.Var(8))))],
        'UI_wrong_substitution_output': [ui(body, 0, q.Var(7), q.Eq(q.Var(7), q.Var(8)))],
        'QK_binder_mismatch': [(5, q.Imp(q.All(0, q.Imp(A, B)), q.Imp(q.All(0, A), q.All(1, B))), [])],
        'vacuity_variable_occurs_free': [(6, q.Imp(body, q.All(0, body)), [])],
        'equality_wrong_axiom_index': [(7, q.EQ_AXIOMS[0], [1])],
        'Q_wrong_axiom_index': [(8, q.Q_AXIOMS[2], [4])],
        'Q_successor_zero_reversed': [(8, q.close([0], q.Not(q.Eq(q.Z, q.Succ(q.Var(0))))), [0])],
        'Q_multiplication_order_changed': [(8, q.close([0, 1], q.Eq(q.Mul(q.Var(0), q.Succ(q.Var(1))), q.Add(q.Var(0), q.Mul(q.Var(0), q.Var(1))))), [5])],
        'MP_premises_reversed': arithmetic[:2] + [(9, inst, [0, 1])],
        'MP_self_reference': arithmetic[:2] + [(9, inst, [1, 2])],
        'MP_wrong_conclusion': arithmetic[:2] + [(9, q.F, [1, 0])],
        'GEN_wrong_binder_annotation': arithmetic[:3] + [(10, q.All(17, arithmetic[2][1]), [2, 18])],
        'GEN_future_reference': [(10, q.All(0, A), [1, 0])],
        'unexpected_axiom_annotation': [(0, q.Imp(A, q.Imp(B, A)), [0])],
        'unknown_rule': [(11, A, [])],
        'bare_false': [(0, q.F, [])],
    }
    negative_records = []
    for name, rows in bad_rows.items():
        xs = q.proof_fields(rows)
        for checker in (
            lambda: q.check_code(q.encode_fields(xs), require_refutation=False),
            lambda: legacy.verify_fields(xs, require_refutation=False),
        ):
            try: checker()
            except (q.Invalid, legacy.Invalid): pass
            else: raise AssertionError(f'mutant accepted: {name}')
        negative_records.append(name)

    base = q.proof_fields(positives['K'])
    malformed = {
        'zero_rows': [0], 'row_count_too_large': [10**10] + base[1:],
        'record_too_long': [base[0], base[1] + 1] + base[2:],
        'record_too_short': [base[0], base[1] - 1] + base[2:],
        'formula_trailing_token': [1, 5, 3, 2, 0, 0, 0],
        'unknown_formula_tag': [1, 4, 3, 1, 9, 0],
        'missing_formula_child': [1, 4, 3, 1, 2, 0],
        'trailing_fields': base + [0], 'negative_field': [-1],
        'boolean_field': [True], 'UI_term_truncation': [1, 8, 4, 3, 2, 0, 0, 2, 1, 2],
    }
    for name, xs in malformed.items():
        try: q.check_fields(xs, require_refutation=False)
        except q.Invalid: pass
        else: raise AssertionError(f'malformed input accepted: {name}')
        negative_records.append(name)
    for name, code in {'zero_G': 0, 'missing_count_G': 1,
                       'truncated_gamma_G': 0b1000,
                       'trailing_G': q.encode_fields(base) * 2}.items():
        try: q.check_code(code, require_refutation=False)
        except q.Invalid: pass
        else: raise AssertionError(f'bad G accepted: {name}')
        negative_records.append(name)

    # The reference algorithm has no recursion-depth cap or numeric-label loop.
    deep = A
    for j in range(2000): deep = q.All(j, deep)
    deep_code = q.encode_fields(q.proof_fields([(3, q.Imp(q.F, deep), [])]))
    deep_result = q.check_code(deep_code, require_refutation=False)
    giant = (1 << 2048) + 3
    large_label = q.Eq(q.Var(giant), q.Var(giant))
    label_code = q.encode_fields(q.proof_fields([(6, q.Imp(large_label, q.All(giant + 1, large_label)), [])]))
    label_result = q.check_code(label_code, require_refutation=False)
    report = {
        'status': 'BOUNDED_CHECKS_PASS', 'positive_prefixes': positive_records,
        'rejected_mutants': negative_records,
        'rule_ids_covered': sorted({rule for r in positive_records for rule in
                                   q.check_fields(q.proof_fields(positives[r['name']]), require_refutation=False)['rules']}),
        'all_positive_prefixes_rejected_in_refutation_mode': True,
        'deep_parse': {'binders': 2000, 'code_bits': deep_code.bit_length(), 'nodes': deep_result['nodes']},
        'large_label': {'label_bits': giant.bit_length(), 'code_bits': label_code.bit_length(), 'nodes': label_result['nodes']},
        'legacy_source_sha256': hashlib.sha256(LEGACY.read_bytes()).hexdigest(),
        'new_checker_sha256': hashlib.sha256((OUT / 'ordinary_q_checker.py').read_bytes()).hexdigest(),
        'literal_binary_compilation': False, 'state_count': None,
    }
    (OUT / 'ordinary-q-checker-tests.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    fixture = {'name': 'quantified_cut_and_shared_lemma',
               'fields': q.proof_fields(identity),
               'code_hex': hex(q.encode_fields(q.proof_fields(identity))),
               'refutation': False}
    (OUT / 'ordinary-q-quantified-prefix.json').write_text(json.dumps(fixture, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({'positive_prefixes': len(positive_records), 'rejected_mutants': len(negative_records),
                      'deep_binders': 2000, 'label_bits': giant.bit_length(), 'status': report['status']}))


if __name__ == '__main__':
    main()
