"""Bounded independent review of the deserialized QIL ordinary-Q verifier.

Use a separate recursive substitution oracle, then compare small G decodings.
Does not run the packager or mutate any worker artifact. No TM claim.
"""
from pathlib import Path
import hashlib
import itertools
import json
import sys
import time

import check_q_substitution as oracle

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'q'))
from qil_runtime import Program, Reject, deserialize, parse_program, serialize


def cons_list(items):
    out = None
    for a in reversed(items):
        out = (a, out)
    return out


def syntax_value(ast):
    tags = {'v': 0, 'z': 1, 's': 2, '+': 3, '*': 4,
            'f': 0, 'e': 1, 'i': 2, 'q': 3}
    return cons_list([tags[ast[0]], *[
        syntax_value(a) if isinstance(a, tuple) else a for a in ast[1:]]])


def flat_list(value):
    out = []
    while value is not None:
        assert isinstance(value, tuple) and len(value) == 2
        out.append(value[0])
        value = value[1]
    return out


def main():
    deadline = time.monotonic() + 55
    path = ROOT / 'q/ordinary_q_fixed.qilb'
    payload = path.read_bytes()
    assert hashlib.sha256(payload).hexdigest() == 'ff91427a6ae845d7106b4e12840f204344744e16d9d0c89bc20364ec1ffdcd7f'
    forms = deserialize(payload, 25629)
    source = (ROOT / 'q/ordinary_q_fixed_complete.qil').read_text(encoding='utf-8')
    assert forms == parse_program(source)
    rebuilt, counts = serialize(forms)
    assert rebuilt == payload
    program = Program(forms)
    q = oracle.q
    assert flat_list(program.data['EQ']) == [syntax_value(a) for a in q.EQ_AXIOMS]
    assert flat_list(program.data['QA']) == [syntax_value(a) for a in q.Q_AXIOMS]
    total_steps = 0

    def run(function, args):
        nonlocal total_steps
        assert time.monotonic() < deadline, 'bounded review deadline exceeded'
        value, info = program.run(function, args, limit=200000)
        total_steps += info['expression_steps']
        return value

    decoded = rejected = 0
    for code in range(4096):
        try:
            expected = q.decode_fields(code)
        except q.Invalid:
            try:
                run('decode', [code])
            except Reject:
                rejected += 1
                continue
            raise AssertionError(('accepted invalid G', code))
        assert flat_list(run('decode', [code])) == expected
        decoded += 1

    terms = [q.Var(0), q.Var(1), q.Var(2), q.Z,
             q.Succ(q.Var(0)), q.Add(q.Var(0), q.Var(1))]
    atoms = [q.Eq(t, u) for t, u in itertools.product(terms[:4], repeat=2)]
    formulas = []
    for atom in atoms:
        for labels in ((), (0,), (1,), (0, 0), (0, 1), (1, 0), (1, 1)):
            formulas.extend([q.close(labels, atom), q.Imp(q.close(labels, atom), atom)])
    valid = capture = omitted = changed = 0
    for formula, term, x in itertools.product(formulas, terms, range(3)):
        def accepts(target):
            return run('sub-f', [syntax_value(formula), x,
                                 syntax_value(term), syntax_value(target)]) == 1
        try:
            target = oracle.substitute(formula, x, term)
        except ValueError:
            def unsafe(a):
                if a[0] == 'v': return term if a[1] == x else a
                if a[0] in ('z', 'f'): return a
                if a[0] == 'q': return a if a[1] == x else ('q', a[1], unsafe(a[2]))
                return (a[0], *(unsafe(c) for c in a[1:]))
            assert not accepts(unsafe(formula))
            capture += 1
            continue
        assert accepts(target)
        valid += 1
        if target != formula:
            assert not accepts(formula)
            omitted += 1
        assert not accepts(q.Imp(target, q.F))
        changed += 1

    result = {
        'status': 'PASS_BOUNDED_INDEPENDENT_QIL_REVIEW',
        'binary_sha256': hashlib.sha256(payload).hexdigest(),
        'exact_serialized_bits': counts['serialized_bits'],
        'complete_source_disk_bytes': len((ROOT / 'q/ordinary_q_fixed_complete.qil').read_bytes()),
        'complete_source_LF_bytes': len(source.encode('utf-8')),
        'source_disk_sha256': hashlib.sha256((ROOT / 'q/ordinary_q_fixed_complete.qil').read_bytes()).hexdigest(),
        'source_LF_sha256': hashlib.sha256(source.encode('utf-8')).hexdigest(),
        'finite_axiom_data_matches_ordinary_convention': True,
        'G_codes_tested': 4096, 'G_decodings_matched': decoded, 'G_rejections_matched': rejected,
        'valid_substitutions': valid, 'capture_rejections': capture,
        'omitted_substitution_rejections': omitted, 'changed_constructor_rejections': changed,
        'successful_expression_steps': total_steps,
        'scope': 'Independent oracle for bounded substitution and G decoding; source/runtime read; no whole-program formal proof, interpreter allocation, or TM count.'
    }
    (ROOT / 'review/qil-independent-review.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__': main()
