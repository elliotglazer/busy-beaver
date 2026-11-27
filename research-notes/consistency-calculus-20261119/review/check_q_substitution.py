"""Independent bounded capture/substitution checks of the ordinary Q verifier."""
from pathlib import Path
import hashlib
import importlib.util
import itertools
import json
import sys

ROOT = Path(__file__).resolve().parent.parent
PATH = ROOT / 'q/ordinary_q_checker.py'
spec = importlib.util.spec_from_file_location('q_reference_under_review', PATH)
q = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = q
spec.loader.exec_module(q)


def fv(term):
    if term[0] == 'v':
        return {term[1]}
    if term[0] == 'z':
        return set()
    return set().union(*(fv(t) for t in term[1:]))


def substitute(ast, x, term, blocked=(), is_term=False):
    tag = ast[0]
    if tag == 'v':
        if ast[1] != x or x in blocked:
            return ast
        if fv(term).intersection(blocked):
            raise ValueError('capture')
        return term
    if tag in ('f', 'z'):
        return ast
    if tag == 'q':
        return ('q', ast[1], substitute(ast[2], x, term, blocked+(ast[1],)))
    return (tag, *(substitute(c, x, term, blocked) for c in ast[1:]))


def accepted(source, x, term, target):
    fields = q.tokens(term)
    row = (4, q.Imp(q.All(x, source), target), [len(fields)]+fields)
    try:
        q.check_code(q.encode_fields(q.proof_fields([row])), require_refutation=False)
    except q.Invalid:
        return False
    return True


def main():
    terms = [q.Var(0), q.Var(1), q.Var(2), q.Z,
             q.Succ(q.Var(0)), q.Add(q.Var(0), q.Var(1))]
    atoms = [q.Eq(t, u) for t, u in itertools.product(terms[:4], repeat=2)]
    formulas = []
    for atom in atoms:
        for labels in ((), (0,), (1,), (0, 0), (0, 1), (1, 0), (1, 1)):
            formulas.append(q.close(labels, atom))
            formulas.append(q.Imp(q.close(labels, atom), atom))
    valid = captured = unchanged_negative = altered_negative = 0
    for formula, term, x in itertools.product(formulas, terms, range(3)):
        try:
            target = substitute(formula, x, term)
        except ValueError:
            # Deliberately substitute while forgetting the capturing binder
            # constraints. This creates a concrete forbidden UI target.
            def unsafe(a):
                if a[0] == 'v': return term if a[1] == x else a
                if a[0] in ('z', 'f'): return a
                if a[0] == 'q':
                    return a if a[1] == x else ('q', a[1], unsafe(a[2]))
                return (a[0], *(unsafe(c) for c in a[1:]))
            assert not accepted(formula, x, term, unsafe(formula))
            captured += 1
            continue
        assert accepted(formula, x, term, target)
        valid += 1
        if target != formula:
            assert not accepted(formula, x, term, formula)
            unchanged_negative += 1
        changed = q.Imp(target, q.F)
        assert not accepted(formula, x, term, changed)
        altered_negative += 1
    result = {'status': 'PASS_BOUNDED_INDEPENDENT_SUBSTITUTION_CHECK',
              'checker_sha256': hashlib.sha256(PATH.read_bytes()).hexdigest(),
              'formula_count': len(formulas), 'term_count': len(terms),
              'valid_substitutions': valid, 'capture_rejections': captured,
              'omitted_substitution_rejections': unchanged_negative,
              'changed_constructor_rejections': altered_negative,
              'scope': 'Independent AST substitution oracle on bounded formulas; not a replacement for the uniform parser/rule proof or literal compilation.'}
    (ROOT / 'review/q-checker-substitution-review.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
