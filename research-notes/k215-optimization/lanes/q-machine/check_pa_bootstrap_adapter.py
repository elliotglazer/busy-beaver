"""Bounded source audit of PA bootstrap admission for preserved Q280.

The peer EFA lane owns physical experiments. This script changes no source or
machine and emits only one small comparison receipt in the Q lane.
"""
from pathlib import Path
import hashlib
import json
import sys

HERE = Path(__file__).resolve().parent
LANES = HERE.parent
sys.path[:0] = [str(HERE), str(LANES / 'formula-encoding/pa196-backend')]
import c0_driver as d
import baseline as pa
from binary_parser_core import CI, clear

s = d.s
INITIAL = [0, 0, 1, 0, 0, 1, 0, 0, 2]
CLEAN = [2, 0, 0, 0, 0, 0, 0, 0, 0]


def run(rows, at, stop, limit=10000):
    cfg = s.graph_intervals(rows)
    assert cfg == s.graph_arithmetic(rows)[0]
    regs = INITIAL.copy()
    increments = decrements = 0
    frames = []
    for step in range(limit):
        frame = {'step': step, 'site': at, 'registers': regs.copy(),
                 'positive_decrements': decrements}
        frames.append(frame)
        if stop(at, regs):
            return {'steps': step, 'increments': increments,
                    'positive_decrements': decrements, 'final': frame,
                    'visited_sites': sorted({f['site'] for f in frames}),
                    'frames': frames}
        (op, *args), dest = cfg[at]
        assert op != 'halt', ('Unexpected halt', step, at, regs)
        if op == 'increment':
            regs[args[0]] += 1
            increments += 1
            at = dest[0]
        elif op == 'decrement':
            r = args[0]
            if regs[r]:
                regs[r] -= 1
                decrements += 1
                at = dest[1]
            else:
                at = dest[0]
        else:
            at = dest[0]
    raise AssertionError('Bounded source trace exhausted')


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    qpath = HERE / 'q-alias2-native-vars.sites.json'
    qraw = qpath.read_bytes()
    qrows = json.loads(qraw)
    qtree = s.tree(qrows)
    summary_path = HERE / 'q280-summary.json'
    before_summary = digest(summary_path)
    physical_path = LANES / 'efa-runtime/pa-bootstrap-trace.json'
    physical = json.loads(physical_path.read_text())
    first = physical['first_candidate_divergence']['last_root']
    assert first['step'] == 4066 and first['site'] == 25
    assert first['logical_registers'] == INITIAL
    assert first['gap_marker'] == 21

    original = run(pa.rows, 25, lambda i, r: i == 25 and r == CLEAN)
    assert original['steps'] == 157
    assert original['positive_decrements'] == 27
    assert not any(50 <= i < 3693 for i in original['visited_sites'])
    actual = [f for f in physical['root_frames']
              if f['step'] >= 4066 and f['logical_registers'] is not None]
    assert len(actual) == len(original['frames'])
    for expected, observed in zip(original['frames'], actual):
        assert expected['site'] == observed['site']
        assert expected['registers'] == observed['logical_registers']
        assert 21 + expected['positive_decrements'] == observed['gap_marker']

    source_results = {}
    for name, rows in [('C0', s.sites(d.base)), ('Q280', qrows)]:
        result = run(rows, 0, lambda i, r: i == 41)
        assert result['final']['registers'] == [6, 0, 5, 0, 2, 0, 0, 0, 0]
        assert not any(f['site'] == 0 and f['registers'] == CLEAN
                       for f in result['frames'])
        source_results[name] = {k: v for k, v in result.items()
                                if k not in ('frames', 'visited_sites')}
        source_results[name]['clean_admission_seen'] = False

    # A closed one-shot adapter. Its loop bodies have no outward branches.
    # Repeated increments are balanced to avoid a long source path.
    adapter = d.q.balance([clear(2), clear(5), clear(8),
                          d.q.balance([CI(1)] * 48), clear(1),
                          (CI(0), CI(0))])
    assert s.boundary(adapter) == (0, 0, False)
    wrapped = (pa.tree[0], (adapter, (qtree, ('CC', 1))))
    wr = s.sites(wrapped)
    wg = s.graph_intervals(wr)
    assert wg == s.graph_arithmetic(wr)[0]
    old = s.graph_intervals(qrows)
    adapter_at = len(s.sites(pa.tree[0]))
    q_at = adapter_at + len(s.sites(adapter))
    trampoline = q_at + len(qrows)
    assert wg[trampoline] == [['identity'], [q_at]]
    redirected = []
    for i, (effect, destinations) in enumerate(old):
        got_effect, got_destinations = wg[q_at + i]
        normalized = [q_at if j == trampoline else j for j in got_destinations]
        assert [got_effect, normalized] == [effect, [q_at+j for j in destinations]]
        if trampoline in got_destinations:
            redirected.append(i)
    reset = run(wr, adapter_at, lambda i, r: i == q_at)
    assert reset['final']['registers'] == CLEAN
    assert reset['steps'] == 158
    assert reset['positive_decrements'] == 52
    assert reset['increments'] == 50
    assert all(adapter_at <= i <= q_at for i in reset['visited_sites'])
    assert qpath.read_bytes() == qraw
    assert digest(summary_path) == before_summary

    report = {
        'status': 'PASS_SOURCE_BOOTSTRAP_COMPARISON',
        'pins': {'Q280_source_sha256': digest(qpath),
                 'Q280_summary_sha256': before_summary,
                 'peer_physical_trace_sha256': digest(physical_path)},
        'dirty_prefix': {'physical_step': 4066, 'gap': 21, 'registers': INITIAL},
        'PA_driver': {k: v for k, v in original.items() if k != 'frames'},
        'PA_physical_source_frames_matched': len(actual),
        'PA_final_gap': 48,
        'C0_driver_results': source_results,
        'proposed_source_adapter': {
            'source_steps': reset['steps'], 'increments': 50,
            'positive_decrements': 52, 'expected_final_gap': 73,
            'adapter_metrics': s.metrics(adapter),
            'whole_wrapper_metrics': s.metrics(wrapped),
            'Q280_cfg_preserved': True,
            'only_redirected_Q280_sites': redirected,
            'adapter_entry': adapter_at, 'Q280_entry': q_at,
            'no_physical_allocation_or_startup_claim': True},
        'scope': 'Exact finite source calculation and comparison with the peer physical trace. '
                 'The new wrapper has not been allocated or physically replayed. '
                 'Q280 and all previous candidate artifacts remain unchanged.'}
    (HERE / 'pa-bootstrap-source-comparison.json').write_text(
        json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, separators=(',', ':')))


if __name__ == '__main__':
    main()
