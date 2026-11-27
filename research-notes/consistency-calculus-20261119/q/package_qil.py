"""Pack, count and run bounded fixtures through the complete fixed QIL verifier."""
import hashlib
import json
from pathlib import Path

import ordinary_q_checker as q
from qil_runtime import Program, Reject, deserialize, parse_program, serialize

HERE = Path(__file__).resolve().parent


def ast_data(tree):
    tags = {'v': 0, 'z': 1, 's': 2, '+': 3, '*': 4,
            'f': 0, 'e': 1, 'i': 2, 'q': 3}
    out = [tags[tree[0]]]
    for child in tree[1:]:
        out.append(ast_data(child) if isinstance(child, tuple) else child)
    return out


def sexp(x):
    return '(' + ' '.join(sexp(y) for y in x) + ')' if isinstance(x, list) else str(x)


def main():
    source = (HERE / 'ordinary_q_fixed.qil').read_text(encoding='utf-8')
    source += '\n(data EQ ' + sexp([ast_data(a) for a in q.EQ_AXIOMS]) + ')\n'
    source += '(data QA ' + sexp([ast_data(a) for a in q.Q_AXIOMS]) + ')\n'
    forms = parse_program(source)
    program = Program(forms)
    # Reject accidental dependencies on a Python helper or an undefined operation.
    calls, body_nodes, body_ops, stack = set(), 0, {}, []
    for form in forms:
        if form[0] == 'def': stack.append(form[3])
    while stack:
        expr = stack.pop()
        body_nodes += 1
        if isinstance(expr, list):
            op = expr[0]
            body_ops[op] = body_ops.get(op, 0) + 1
            calls.add(op)
            stack.extend(expr[2:] if op == 'let' else expr[1:])
    assert calls <= set(program.defs) | set(program.PRIMITIVES) | {'if', 'let'}
    payload, counts = serialize(forms)
    decoded = deserialize(payload, counts['serialized_bits'])
    assert decoded == forms
    program = Program(decoded)
    (HERE / 'ordinary_q_fixed_complete.qil').write_text(source, encoding='utf-8')
    (HERE / 'ordinary_q_fixed.qilb').write_bytes(payload)

    A, B, C = q.Eq(q.Z, q.Z), q.Not(q.Eq(q.Succ(q.Z), q.Z)), q.All(3, q.Eq(q.Var(3), q.Var(3)))
    cases = []
    def add(name, rows, expected=True):
        cases.append((name, q.encode_fields(q.proof_fields(rows)), expected))
    for i, ax in enumerate(q.EQ_AXIOMS): add(f'EQ{i}', [(7, ax, [i])])
    for i, ax in enumerate(q.Q_AXIOMS): add(f'Q{i}', [(8, ax, [i])])
    add('K', [(0, q.Imp(A, q.Imp(B, A)), [])])
    add('S', [(1, q.Imp(q.Imp(A, q.Imp(B, C)), q.Imp(q.Imp(A, B), q.Imp(A, C))), [])])
    add('Peirce', [(2, q.Imp(q.Imp(q.Imp(A, B), A), A), [])])
    add('EF', [(3, q.Imp(q.F, A), [])])
    add('QK', [(5, q.Imp(q.All(0, q.Imp(A, B)), q.Imp(q.All(0, A), q.All(0, B))), [])])
    add('V', [(6, q.Imp(A, q.All(0, A)), [])])
    body = q.Eq(q.Add(q.Var(0), q.Z), q.Var(0))
    t = q.Succ(q.Z)
    inst = q.Eq(q.Add(t, q.Z), t)
    arithmetic = [(8, q.Q_AXIOMS[2], [2]),
                  (4, q.Imp(q.Q_AXIOMS[2], inst), [len(q.tokens(t))] + q.tokens(t)),
                  (9, inst, [1, 0]), (10, q.All(17, inst), [2, 17])]
    add('UI_MP_GEN', arithmetic)
    fixture = json.loads((HERE / 'ordinary-q-quantified-prefix.json').read_text(encoding='utf-8'))
    cases.append(('quantified_shared_lemma', int(fixture['code_hex'], 16), True))
    source_body = q.All(1, q.Eq(q.Var(0), q.Var(1)))
    target_body = q.All(1, q.Eq(q.Var(2), q.Var(1)))
    add('nested_UI', [(4, q.Imp(q.All(0, source_body), target_body), [2, 0, 2])])
    shadow = q.All(0, q.Eq(q.Var(0), q.Var(0)))
    add('shadow_UI', [(4, q.Imp(q.All(0, shadow), shadow), [2, 0, 1])])
    vacuous = q.All(1, q.Eq(q.Var(2), q.Var(2)))
    add('vacuous_UI', [(4, q.Imp(q.All(0, vacuous), vacuous), [2, 0, 1])])
    add('capture_mutation', [(4, q.Imp(q.All(0, source_body), q.All(1, q.Eq(q.Var(1), q.Var(1)))), [2, 0, 1])], False)
    add('K_mutation', [(0, q.Imp(A, q.Imp(B, B)), [])], False)
    add('S_mutation', [(1, q.Imp(q.Imp(A, q.Imp(B, C)), q.Imp(q.Imp(A, B), q.Imp(B, C))), [])], False)
    add('Peirce_mutation', [(2, q.Imp(q.Imp(q.Imp(A, B), A), B), [])], False)
    add('EF_mutation', [(3, q.Imp(A, B), [])], False)
    add('QK_mutation', [(5, q.Imp(q.All(0, q.Imp(A, B)), q.Imp(q.All(0, A), q.All(1, B))), [])], False)
    add('V_mutation', [(6, q.Imp(body, q.All(0, body)), [])], False)
    add('EQ_index_mutation', [(7, q.EQ_AXIOMS[0], [1])], False)
    add('Q_index_mutation', [(8, q.Q_AXIOMS[0], [1])], False)
    add('MP_reversed', arithmetic[:2] + [(9, inst, [0, 1])], False)
    add('MP_self', arithmetic[:2] + [(9, inst, [1, 2])], False)
    add('GEN_label_mutation', arithmetic[:3] + [(10, q.All(17, inst), [2, 18])], False)
    add('GEN_future', [(10, q.All(0, A), [1, 0])], False)
    add('bare_false', [(0, q.F, [])], False)
    cases.extend([('empty_G', 1, False), ('zero_G', 0, False), ('truncated_G', 8, False)])
    results = []
    for name, code, expected in cases:
        try:
            value, runtime = program.run('verify', [code, 0], limit=5000000)
            actual = value == 1
        except Reject:
            actual, runtime = False, None
        assert actual == expected, (name, actual, expected)
        try:
            q.check_code(code, require_refutation=False)
            oracle = True
        except q.Invalid:
            oracle = False
        assert actual == oracle, (name, 'reference mismatch')
        if expected:
            value, _ = program.run('verify', [code, 1], limit=5000000)
            assert value == 0, 'theorem accepted as refutation'
        results.append({'name': name, 'accepted_prefix': actual, 'code_bits': code.bit_length(), 'runtime': runtime})
    counts.update({'function_definitions': len(program.defs), 'data_tables': len(program.data),
                   'body_expression_nodes': body_nodes,
                   'body_instruction_forms': sum(body_ops.values()),
                   'body_instruction_inventory': dict(sorted(body_ops.items())),
                   'primitive_operations': list(program.PRIMITIVES),
                   'source_bytes_UTF8': len(source.encode('utf-8')),
                   'readable_source_hash_and_count_normalization': 'LF',
                   'serialized_sha256': hashlib.sha256(payload).hexdigest(),
                   'complete_source_sha256': hashlib.sha256(source.encode('utf-8')).hexdigest(),
                   'complete_source_physical_bytes': (HERE / 'ordinary_q_fixed_complete.qil').stat().st_size,
                   'complete_source_physical_sha256': hashlib.sha256((HERE / 'ordinary_q_fixed_complete.qil').read_bytes()).hexdigest()})
    report = {'status': 'FIXED_QIL_PROGRAM_BOUNDED_TEST_PASS', 'counts': counts, 'cases': results,
              'tests_execute_deserialized_binary_program': True,
              'diagnostic_expression_limit_per_case': 5000000,
              'all_accepted_prefixes_reject_in_refutation_mode': True,
              'ordinary_convention': 'exact H_Q/G', 'binary_TM_compiled': False,
              'binary_TM_state_count': None, 'full_B_dense_equivalence': False,
              'CT_halting_encoding_accepted': False}
    (HERE / 'ordinary-q-fixed-program-receipt.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({'status': report['status'], 'cases': len(results),
                      'functions': len(program.defs), 'instruction_forms': counts['body_instruction_forms'],
                      'serialized_bits': counts['serialized_bits'], 'serialized_bytes': len(payload)}))


if __name__ == '__main__': main()
