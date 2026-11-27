"""Ground Q in the published PA196 driver, changing only AX emission.

The ten emitted nonlogical rows are Q280's nine rows, recoded with
Imp=4*pair and Eq=4*pair+3, followed by Eq(S(0),0)->1. Term App remains
2*pair. The original driver, early AX prefix, and final guard are retained.
"""
from pathlib import Path
import hashlib
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'formula-encoding/pa196-backend'))
import baseline as pa
import q_alias2 as old

s, sp = pa.s, pa.sp
A, I, E = old.A, old.I, old.E
inc = ('CI', 1)
four = ((inc, inc), (inc, inc))
shorten_count = 0


def shorten(t):
    global shorten_count
    if t == four:
        shorten_count += 1
        return inc, inc
    return t if s.leaf(t) else tuple(shorten(c) for c in t)


pair2 = shorten(pa.mac['I'])
assert shorten_count == 1
mac = {'a': pa.mac['b'], 'b': pa.mac['a'], 'c': pa.mac['c'],
       'I': pa.mac['I'], 'E': pa.mac['E'], 'A': pair2}
for n in range(4):
    mac[str(n)] = sp.serial([pa.mac['Z']] + [inc] * n)

forbidden = E(A('1', '0'), '0')
bridge = I(forbidden, '1')
axioms = old.axioms + [('falsity_bridge', bridge)]
tokens = [t for _, f in axioms for t in old.q.tokens(f)]
emitter = old.q.balance([mac[t] for t in tokens])
source = sp.apply_closed_splices(pa.tree, {(503, 3658): emitter})


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def emit_report(tree, output_name, extra=None):
    rows = s.sites(tree)
    cfg = s.graph_intervals(rows)
    assert cfg == s.graph_arithmetic(rows)[0]
    ax_prefix = '10101001'
    before = {p: (o, a) for p, o, a in pa.rows if not p.startswith(ax_prefix)}
    after = {p: (o, a) for p, o, a in rows if not p.startswith(ax_prefix)}
    assert before == after
    # Every original outside-AX target stays outside AX or enters the same
    # first AX leaf. Compare by source path so the changing leaf count is inert.
    original_cfg = s.graph_intervals(pa.rows)
    index = {p: i for i, (p, _, _) in enumerate(rows)}
    for i, (path, _, _) in enumerate(pa.rows):
        if path.startswith(ax_prefix):
            continue
        j = index[path]
        assert original_cfg[i][0] == cfg[j][0]
        assert [pa.rows[k][0] for k in original_cfg[i][1]] == [rows[k][0] for k in cfg[j][1]]
    raw = s.compact(rows)
    path = HERE / output_name
    path.write_bytes(raw)
    report = {'status': 'PA_DRIVER_Q_SOURCE', 'source_sha256': sha(raw),
              'source': str(path), 'metrics': s.metrics(tree),
              'changed_original_interval': [503, 3658],
              'unchanged_outside_AX_prefix': ax_prefix,
              'unchanged_outside_AX_leaves': len(before),
              'nonlogical_rows': len(axioms), 'stack_heads': 11,
              'implication': '4*Cantor', 'equality': '4*Cantor+3',
              'application': '2*Cantor', 'falsity': 1,
              'forbidden_equality': 15, 'bridge': 548,
              'original_prefix_and_guard_retained': True,
              'scope': 'Exact source construction. No physical count or kernel claim.'}
    if extra:
        report.update(extra)
    path.with_suffix('.report.json').write_text(json.dumps(report, indent=2) + '\n')
    return report


def main():
    print(json.dumps(emit_report(source, 'q-pa-driver.sites.json')))


if __name__ == '__main__':
    main()
