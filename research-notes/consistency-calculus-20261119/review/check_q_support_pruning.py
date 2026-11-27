"""Independent generated shared-proof checks of the worker's pruning map."""
from pathlib import Path
import hashlib
import json
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'q' / 'astra62'))
from prune import prune, q


def substitute(t, x, value):
    tag = t[0]
    if tag == 'v':
        return value if t[1] == x else t
    if tag in ('z', 'f'):
        return t
    if tag == 'q':
        if t[1] == x:
            return t
        # All inserted terms below are closed, so capture is impossible.
        return q.All(t[1], substitute(t[2], x, value))
    return (tag, *(substitute(c, x, value) for c in t[1:]))


def make_proof(seed):
    rng = random.Random(seed)
    rows = [(7, a, [i]) for i, a in enumerate(q.EQ_AXIOMS)]
    rows += [(8, a, [i]) for i, a in enumerate(q.Q_AXIOMS)]
    def put(rule, formula, ann):
        rows.append((rule, formula, ann))
        return len(rows) - 1
    # Opaque formulas give pruning something to remove. These are used as
    # shared premises later, not merely left as dead independent axioms.
    for j in range(5):
        x = (1 << (33 + j)) + j + 17
        a = q.All(x, q.Imp(q.Eq(q.Var(x), q.Succ(q.Var(x))), q.F))
        b = q.Eq(q.Mul(q.Var(j), q.Var(x)), q.Add(q.Var(x), q.Var(j)))
        put(0, q.Imp(a, q.Imp(b, a)), [])
    shared = list(range(len(rows)))
    for step in range(36):
        i = rng.choice(shared)
        a = rows[i][1]
        if step % 3 == 0:
            j = rng.choice(shared)
            b = rows[j][1]
            k = put(0, q.Imp(a, q.Imp(b, a)), [])
            m = put(9, q.Imp(b, a), [k, i])
            end = put(9, a, [m, j])
        elif step % 3 == 1:
            x = rng.choice((0, 1, 17, (1 << 89) + 9))
            g = put(10, q.All(x, a), [i, x])
            value = q.Succ(q.Succ(q.Z)) if step % 2 else q.Add(q.Z, q.Succ(q.Z))
            target = substitute(a, x, value)
            term = q.tokens(value)
            u = put(4, q.Imp(rows[g][1], target), [len(term), *term])
            end = put(9, target, [u, g])
        else:
            # Identity with an arbitrary formula, using five checked rows.
            b = q.All((1 << 71) + step, a)
            k1 = put(0, q.Imp(b, q.Imp(q.Imp(b, b), b)), [])
            k2 = put(0, q.Imp(b, q.Imp(b, b)), [])
            s = put(1, q.Imp(rows[k1][1], q.Imp(rows[k2][1], q.Imp(b, b))), [])
            m = put(9, q.Imp(rows[k2][1], q.Imp(b, b)), [s, k1])
            end = put(9, q.Imp(b, b), [m, k2])
        if len(q.tokens(rows[end][1])) < 350:
            shared.append(end)
    # Force two different shared derivations into the dependency of the end.
    i, j = shared[-1], shared[-5]
    a, b = rows[i][1], rows[j][1]
    k = put(0, q.Imp(a, q.Imp(b, a)), [])
    m = put(9, q.Imp(b, a), [k, i])
    put(9, a, [m, j])
    return q.proof_fields(rows)


def main():
    results = []
    for seed in range(40):
        before = make_proof(seed)
        q.check_fields(before, require_refutation=False)
        after = prune(before, refutation=False)
        q.check_fields(after, require_refutation=False)
        assert after[0] <= before[0]
        # Idempotence is not required: a second pruning may remove flags
        # that became unnecessary after the first syntactic replacement.
        twice = prune(after, refutation=False)
        q.check_fields(twice, require_refutation=False)
        results.append({'seed': seed, 'rows_before': before[0], 'rows_after': after[0],
                        'bits_before': q.encode_fields(before).bit_length(),
                        'bits_after': q.encode_fields(after).bit_length()})
    files = ['q/ordinary_q_checker.py', 'q/astra62/prune.py',
             'q/astra62/projection.py', 'review/check_q_support_pruning.py']
    out = {'status': 'PASS', 'proofs': len(results), 'seed_range': [0, 39],
           'scope': 'ordinary theorem prefixes with shared MP, GEN, UI, binder shadowing and large labels; not a refutation search or global width theorem',
           'rows_checked_before': sum(r['rows_before'] for r in results),
           'rows_checked_after': sum(r['rows_after'] for r in results),
           'every_example_shorter': all(r['bits_after'] < r['bits_before'] for r in results),
           'files': {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in files},
           'results': results}
    (ROOT / 'review/q-support-pruning-independent.json').write_text(json.dumps(out, indent=2) + '\n')
    print(json.dumps({k: v for k, v in out.items() if k not in ('files', 'results')}))


if __name__ == '__main__':
    main()
