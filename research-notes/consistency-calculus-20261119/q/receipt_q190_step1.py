"""Independently count the two new literal cost probes and pin this packet."""
from pathlib import Path
import hashlib
import json

root = Path(__file__).resolve().parent
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

results = []
for name, expected in [('cadj-no-sym-original', 214), ('cadj-no-sym-reversed', 215)]:
    folder = root / name
    allocation = json.loads((folder / 'allocation.json').read_text())
    table = folder / 'candidate.native.tm'
    rows = {}
    start = None
    for line in table.read_text().splitlines():
        if line.startswith('#! start '):
            start = int(line.split()[-1])
        elif line.strip() and not line.startswith('#'):
            q, r, w, direction, target = line.split()
            q, r, w, target = map(int, [q, r, w, target])
            assert r in (0, 1) and w in (0, 1)
            assert direction in ('L', 'R')
            assert (q, r) not in rows
            rows[q, r] = (w, direction, target)
    states = {q for q, _ in rows}
    terminal = {t for _, _, t in rows.values()} - states
    assert len(terminal) == 1
    assert start == allocation['native_start']
    assert all((q, b) in rows for q in states for b in (0, 1))
    reached, todo = {start}, [start]
    while todo:
        q = todo.pop()
        for bit in (0, 1):
            t = rows[q, bit][2]
            if t in states and t not in reached:
                reached.add(t)
                todo.append(t)
    assert reached == states and len(states) == expected
    assert allocation['status'] == 'PREFIX_PASS'
    # The allocator's field hashes its pre-allocation input T. Its final
    # candidate table N is written later and needs an independent hash.
    source = root / (name + '.sites.json')
    assert sha(source) == allocation['source_sha256']
    results.append(dict(
        name=name, source_sha256=sha(source), native_table_sha256=sha(table),
        allocator_input_table_sha256=allocation['native_table_sha256'],
        allocation_sha256=sha(folder / 'allocation.json'),
        prefix_map_sha256=sha(folder / 'prefix-map.json'),
        reachable_literal_working_states=len(states), rows=len(rows),
        native_start=start, native_halt=next(iter(terminal)),
        decoder_status=allocation['status'],
        accepted_Q_calculus=False, ordinary_Q_internal_iff=False,
        full_runtime_verification=False))
receipt = dict(
    status='MEASURED_UNACCEPTED_COST_PROBES', target=190,
    metatheory='I-Delta0 + Omega1',
    report_sha256=sha(root / 'Q190-STEP1.md'),
    generator_sha256=sha(root / 'probe_cadj_without_sym.py'),
    source_price_receipt_sha256=sha(root / 'cadj-no-sym-price.json'),
    census_script_sha256=sha(Path(__file__)), candidates=results,
    interpretation='Control-graph reachability is a literal table census, not tape-sensitive blank-start reachability.',
    obligations=['Native equality adapter', 'Ordinary first-order Q proof translations in B',
                 'Source-to-literal halting bridge in B without a guard or cut',
                 'All-natural runtime proof', 'Reachable count at most 190'])
(root / 'q190-step1-receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt, indent=2))
