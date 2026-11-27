"""Bounded source pricing for two published Q-equivalent adjunction theories.

This is a source-level comparison only. No binary table or new kernel proof.
The source has explicit reflexivity: PS2 cannot supply E(x,x) for all terms.
"""
from pathlib import Path
from collections import Counter
from itertools import product
import hashlib
import json
import time
import q_pa_driver as q
import word_dp

HERE = Path(__file__).resolve().parent
A, I, E = q.A, q.I, q.E
a, b, c = 'a', 'b', 'c'
F = E(A('0', '0'), '0')
bridge = I(F, '1')
lhs = E(A(A(a, b), c), A(a, b))
left = E(A(a, c), a)
right = E(c, b)
common = [
    ('reflexivity', E(a, a)),
    ('common_origin', I(E(c, a), I(E(c, b), E(a, b)))),
    ('congruence_left', I(E(a, b), E(A(a, c), A(b, c)))),
    ('congruence_right', I(E(a, b), E(A(c, a), A(c, b)))),
]
theories = {
    'ps0': [
        ('PS1', I(E(A('0', a), '0'), F)),
        ('PS2', E(A(A(a, b), b), A(a, b))),
        ('PS3', E(A(A(a, b), c), A(A(a, c), b))),
        ('PS4_forward', I(lhs, I(I(left, F), right))),
    ],
    'minimal_predicative': [
        ('N1', I(E(A('0', a), '0'), F)),
        ('N2_forward', I(lhs, I(I(left, F), right))),
        ('N2_left', I(left, lhs)),
        ('N2_right', I(right, lhs)),
    ],
}
mac = dict(q.mac)
mac['A'] = q.sp.serial([q.pair2, ('CI', 1), ('CI', 1)])


def evaluate(f, env):
    if isinstance(f, str):
        return int(f) if f.isdigit() else env[f]
    tag, x, y = f
    x, y = evaluate(x, env), evaluate(y, env)
    if tag == 'A':
        return x | (1 << y)
    if tag == 'E':
        return x == y
    if tag == 'I':
        return not x or y
    raise ValueError(tag)


def formula_counts(f, out=None):
    if out is None:
        out = Counter()
    if not isinstance(f, str):
        out[f[0]] += 1
        formula_counts(f[1], out)
        formula_counts(f[2], out)
    return out


def main():
    word_dp.e.mac = mac
    report = {'status': 'SYMBOLIC_Q_EQUIVALENT_THEORY_COMPARISON',
              'term_codec': 'A(x,y)=2*Cantor(x,y)+2; 0 zero; odd codes free constants',
              'formula_codec': 'I=4*Cantor; E=4*Cantor+3; logical false=1',
              'relative_false': 15, 'bridge': 548,
              'reference': 'https://arxiv.org/pdf/1707.03531, section14',
              'Q229': {'dag_nodes': 209, 'leaf_occurrences': 3351,
                       'maximum_depth': 45, 'maximum_zero_run': 6},
              'variants': {}}
    for name, theory in theories.items():
        axioms = theory + common + [('bridge', bridge)]
        cases = 0
        for values in product(range(4), repeat=3):
            env = dict(zip((a, b, c), values))
            assert not evaluate(F, env)
            for label, f in axioms[:-1]:
                assert evaluate(f, env), (name, label, env)
                cases += 1
        tokens = [token for _, f in axioms for token in q.old.q.tokens(f)]
        emitter = q.old.q.balance([mac[t] for t in tokens])
        source = q.sp.apply_closed_splices(q.pa.tree, {(503, 3658): emitter})
        started = time.monotonic()
        opt = word_dp.optimize(source, 503, 503+q.sp.size(emitter), tokens,
                               width=1, zero_bound=6)
        assert q.s.graph_intervals(q.s.sites(opt)) == q.s.graph_intervals(q.s.sites(source))
        # The same closed dummy2 replacement as Q229, before any changed size.
        final = q.sp.apply_closed_splices(opt, {(50, 131): q.mac['2']})
        rows = q.s.sites(final)
        assert q.s.graph_intervals(rows) == q.s.graph_arithmetic(rows)[0]
        original_out = {p:(op,n) for p,op,n in q.pa.rows if not p.startswith('10101001')}
        final_out = {p:(op,n) for p,op,n in rows if not p.startswith('10101001')}
        assert original_out == final_out
        raw = q.s.compact(rows)
        path = HERE / ('adjunction-'+name+'.sites.json')
        path.write_bytes(raw)
        counts = Counter()
        for _, f in axioms:
            counts.update(formula_counts(f))
        report['variants'][name] = {
            'families': len(axioms), 'theory_clauses': len(theory),
            'equality_clauses': len(common), 'axioms': axioms,
            'finite_model_cases': cases, 'expanded_constructors': dict(counts),
            'before': q.s.metrics(source), 'optimized': q.s.metrics(final),
            'optimization_seconds': time.monotonic()-started,
            'source': str(path), 'sha256': hashlib.sha256(raw).hexdigest(),
            'all_outside_AX_paths_preserved': True,
            'scope': 'Source price and bounded model checks; no physical allocation or new proof claim.'}
    out = HERE/'adjunction-source-price.json'
    out.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: v for k,v in report.items() if k!='variants'}))
    for name, v in report['variants'].items():
        print(json.dumps({'name':name, **{k:v[k] for k in ('families','optimized','finite_model_cases','sha256')}}))


if __name__ == '__main__':
    main()
