"""Retain the exact PA blank trace through its first AX entry.

No new source instruction runs on this prefix. Keep its read rows immutable
during bounded allocation and use its full final tape as the admission frame.
"""
from pathlib import Path
import hashlib
import json
import sys
import q_pa_driver as q

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'efa-runtime'))
from trace_pa_bootstrap import frame

pa = q.pa
table = pa.T
state, head, tape = 74, 0, set()
used = set()
root_sites = set()
for step in range(300000):
    if state == 84:
        f = frame(tape, head)
        if f.get('logical_registers') is not None and f['file_error'] is None:
            root_sites.add(f['site'])
            if f['site'] == 50:
                assert f['logical_registers'] == [4, 0, 0, 0, 0, 0, 0, 0, 0]
                assert f['gap_marker'] == 77 and f['left'] == [-1]
                break
    key = state, int(head in tape)
    used.add(key)
    w, d, state = table[key]
    if w:
        tape.add(head)
    else:
        tape.discard(head)
    head += d
else:
    raise AssertionError('First AX frame not reached within bounded prefix')
assert not any(50 < site < 3693 for site in root_sites)
report = {'status': 'EXACT_ORIGINAL_PA_FIRST_AX_FRAME', 'steps': step,
          'native_start': 74, 'native_root': 84, 'head': head,
          'final_frame': f, 'source_sites_before_and_at_entry': sorted(root_sites),
          'used_rows': sorted(used), 'no_prior_AX_execution': True,
          'scope': 'Concrete original-table prefix, to be replayed on the candidate.'}
(HERE / 'pa-q-first-ax-bootstrap.json').write_text(json.dumps(report, indent=2)+'\n')

engine_path = HERE.parent / 'physical-folds/pa196-normalized-runtime-rows.json'
engine = json.loads(engine_path.read_text())
protected = {(r['q'], r['read']) for r in engine['protected_rows']} | used
box_path = pa.HERE / 'native-box-protected-rows.json'
protected |= {(r['q'], r['read']) for r in json.loads(box_path.read_text())['rows']}
rows = [{'q': a, 'read': b, 'write': table[a,b][0],
         'direction': table[a,b][1], 'target': table[a,b][2]}
        for a,b in sorted(protected)]
out = {'scope': 'Original normalized runtime plus native boxes and exact finite '
                'blank startup through first AX entry. Candidate runtime still required.',
       'rows': rows, 'startup_steps': step,
       'source_prefix_sha256': hashlib.sha256((HERE/'pa-q-first-ax-bootstrap.json').read_bytes()).hexdigest()}
(HERE / 'pa-q-startup-protected-rows.json').write_text(json.dumps(out, indent=2)+'\n')
print(json.dumps({'steps':step,'first_AX_gap':77,'protected_rows':len(rows),
                  'physical_file_length':len(f['physical_file'])}))
