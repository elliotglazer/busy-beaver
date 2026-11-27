"""Conservative full-first-order AS source, with an explicit equality repair.

Only the old bundle interval is replaced. Native GEN, rho8, six logical
heads, command decoding, MP and guard/cleanup stay byte-for-byte as trees.
No claim about a binary table or a kernel proof is made here.
"""
from pathlib import Path
import hashlib
import json
import sys

HERE = Path(__file__).resolve().parent
LANES = HERE.parents[1]
sys.path.insert(0, str(LANES / 'formula-encoding/pa196-backend'))
import baseline as pa

s, sp = pa.s, pa.sp
I, R, Q, E = pa.I, pa.R, pa.Q, pa.E
F = 'F'
N = lambda a: I(a, F)
And = lambda a, b: N(I(a, N(b)))
Or = lambda a, b: I(N(a), b)
Iff = lambda a, b: And(I(a, b), I(b, a))
Ex = lambda x, a: N(Q(x, N(a)))

# R(container, member), Q(binder, body). These are closed sentences.
empty = Ex('0', Q('1', N(R('0', '1'))))
rhs = Or(R('0', '3'), E('3', '1'))
adjunction = Q('0', Q('1', Ex('2', Q('3', Iff(R('2', '3'), rhs)))))
separate = And(empty, adjunction)
reset_rhs = And(N(R('0', '1')), rhs)
reset = Q('0', Q('1', Ex('2', Q('3', Iff(R('2', '3'), reset_rhs)))))

# a=H, b=D, c=A in the native register layout. The witness is outgoing,
# hence use a common TARGET here. Incoming common-origin alone is unsafe.
equality_repair = I(E('a', 'c'), I(E('b', 'c'), E('a', 'b')))
eq_vac = I(E('a', 'b'), Q('c', E('a', 'b')))
mem_vac = I(R('a', 'b'), Q('c', R('a', 'b')))
bundle = lambda theory: N(I(eq_vac, I(mem_vac, N(theory))))

mac = dict(pa.mac)
for value in range(4):
    mac[str(value)] = sp.serial([pa.mac['Z']] + [pa.mac['+']] * value)

def balanced(items):
    if len(items) == 1:
        return items[0]
    k = len(items) // 2
    return balanced(items[:k]), balanced(items[k:])

def free(f):
    if isinstance(f, str):
        return set()
    op, a, b = f
    if op in ('R', 'E'):
        return {a, b}
    if op == 'Q':
        return free(b) - {a}
    return free(a) | free(b)

def code(f, env):
    if isinstance(f, str):
        return 1 if f == 'F' else env[f] if f in env else int(f)
    op, a, b = f
    x, y = code(a, env), code(b, env)
    if op == 'Q':
        x, y = y, x
    pair = (x + y) * (x + y + 1) // 2 + y
    return 4 * pair + {'I': 0, 'R': 1, 'Q': 2, 'E': 3}[op]

def make(theory):
    assert not free(theory)
    formulas = [equality_repair, bundle(theory)]
    tokens = [t for f in formulas for t in pa.postfix(f)]
    emitter = balanced([mac[t] for t in tokens])
    tree = sp.apply_closed_splices(pa.tree, {(2258, 3658): emitter})
    rows = s.sites(tree)
    before, after = s.graph_intervals(pa.rows), s.graph_intervals(rows)
    assert after == s.graph_arithmetic(rows)[0]
    delta = len(rows) - len(pa.rows)
    def remap(i):
        return i if i < 2258 else i + delta if i >= 3658 else 2258
    outside = 0
    for i in list(range(2258)) + list(range(3658, len(pa.rows))):
        j = remap(i)
        assert pa.rows[i][1:] == rows[j][1:]
        assert before[i][0] == after[j][0]
        assert [remap(k) for k in before[i][1]] == after[j][1]
        outside += 1
    return tree, tokens, outside

def main():
    reports = {}
    for name, theory in [('separate', separate), ('reset', reset)]:
        tree, tokens, outside = make(theory)
        rows = s.sites(tree)
        raw = s.compact(rows)
        path = HERE / ('as-' + name + '.sites.json')
        path.write_bytes(raw)
        reports[name] = {
            'source': str(path), 'source_sha256': hashlib.sha256(raw).hexdigest(),
            'metrics': s.metrics(tree), 'formulas': [equality_repair, bundle(theory)],
            'tokens': tokens, 'emitter_interval': [2258, len(rows) - 154],
            'original_interval': [2258, 3658], 'outside_instructions_checked': outside,
            'GEN_rho8_six_heads_MP_and_guard_retained': True,
            'equality_repair': 'outgoing common-target',
            'unconditional_logical_heads': 7, 'stack_heads_before_saved_top': 9,
            'pushed_items_including_saved_top': 10,
            'guard': 'A != H and A != D', 'explicit_IRR_emitted': False,
            'calibration_theory': 'classical first-order AS plus irreflexivity',
            'scope': 'Source/CFG price only; full-FOL calibration review pending.'}
    result = {'status': 'FULL_FOL_AS_SOURCE_PRICE', 'variants': reports}
    (HERE / 'as-baseline-report.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k: {a: v[a] for a in ('source_sha256', 'metrics', 'emitter_interval',
          'outside_instructions_checked')} for k, v in reports.items()}))

if __name__ == '__main__':
    main()
