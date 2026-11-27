"""Reproduce the single unguarded binary-Q candidate; no accepted file changed."""
from pathlib import Path
import hashlib
import json
import sys
BASE = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(BASE / 'lanes/q-machine'))
import binary_formula_n as b
import q_pa_cleanup as cleanup
from binary_parser_core import clear

def main():
    b.gate = lambda c, D, H: b.n1(D)
    assert b.word_checks() == 19
    path = BASE / 'lanes/q-machine/binary-formula-n.sites.json'
    assert hashlib.sha256(path.read_bytes()).hexdigest() == 'd0932824189b8687463049cf2455f62e3732d947848b8d6b405355544091ec0c'
    old_rows = json.loads(path.read_text())
    old_tree = b.q.s.tree(old_rows)
    old_cfg = b.q.s.graph_intervals(old_rows)
    start, end = b.mapped(3658), b.mapped(3692)
    assert (start, end) == (2437, 2471)
    assert old_rows[end][1:] == ['CB', 1]
    replacement = ((clear(3), clear(4)), clear(5))
    new = cleanup.replace_guard(old_tree, start, end, replacement)
    rows = b.q.s.sites(new)
    cfg = b.q.s.graph_intervals(rows)
    assert cfg == b.q.s.graph_arithmetic(rows)[0]
    delta = b.q.sp.size(replacement) - (end-start)
    def remap(i):
        if i <= start:
            return i
        assert i >= end, ('External entry into removed guard', i)
        return i + delta
    for i in list(range(start)) + list(range(end, len(old_rows))):
        j = remap(i)
        assert list(rows[j][1:]) == old_rows[i][1:]
        assert cfg[j] == [old_cfg[i][0], [remap(k) for k in old_cfg[i][1]]]
    raw = b.q.s.compact(rows)
    assert hashlib.sha256(raw).hexdigest() == '9ce76bc3a739a7e655d5bcccf7646085fba8ad7f3049b4c13f5161afb7d67b33'
    target = Path(__file__).with_name('q-binary-unguarded.sites.json')
    target.write_bytes(raw)
    print(json.dumps({'source_sha256': hashlib.sha256(raw).hexdigest(), 'metrics': b.q.s.metrics(new), 'word_identities': 19}))

if __name__ == '__main__':
    main()
