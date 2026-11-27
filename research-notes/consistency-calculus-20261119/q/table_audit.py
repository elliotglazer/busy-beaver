"""Bounded, source-independent literal Q218 table census and bisimulation test.

Reads the pinned baseline only. All outputs stay alongside this script.
No machine execution or proof-verifier replay.
"""
from pathlib import Path
import hashlib, json

OUT = Path(__file__).resolve().parent
SRC = Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes\q-machine\viable-alternative\q-full218\machine.tm')
data = SRC.read_bytes()
assert hashlib.sha256(data).hexdigest() == 'd147363c8afd6bcc352777c1ed3a76bfc2f02826120215e9a3c4d5311164302b'
rows = {}
for line in data.decode().splitlines():
    q, r, w, d, target = line.split()
    key = (int(q), int(r))
    assert key not in rows
    assert d in ('L', 'R') and int(w) in (0, 1)
    rows[key] = (int(w), d, int(target))
states = sorted({q for q, _ in rows})
halt = 218
assert states == list(range(218)) and len(rows) == 436
assert all((q,b) in rows for q in states for b in (0,1))
assert all(t in states or t == halt for _,_,t in rows.values())
reach, pending = {0}, [0]
while pending:
    q = pending.pop()
    for b in (0,1):
        t = rows[q,b][2]
        if t != halt and t not in reach:
            reach.add(t)
            pending.append(t)

# Greatest deterministic Mealy bisimulation: corresponding states write the
# same symbol, move the same direction, and enter equivalent states for each
# read bit. The halt is its own distinguished class. This preserves every
# configuration, tape contents, head position, and successful step count.
partition = {q: 0 for q in states}
partition[halt] = -1
rounds = []
while True:
    ids, new = {}, {halt:-1}
    for q in states:
        signature = tuple((w,d,partition[t]) for b in (0,1) for w,d,t in [rows[q,b]])
        new[q] = ids.setdefault(signature,len(ids))
    rounds.append(len(ids))
    if all(partition[q] == new[q] for q in states):
        partition = new
        break
    partition = new
classes = {}
for q in states:
    classes.setdefault(partition[q], []).append(q)
merged = [v for v in classes.values() if len(v)>1]
receipt = dict(
    baseline=str(SRC), sha256=hashlib.sha256(data).hexdigest(),
    working_states=len(states), reachable_control_states=len(reach), rows=len(rows),
    refinement_round_class_counts=rounds, quotient_working_states=len(classes),
    merge_classes=merged, reduction=len(states)-len(classes),
    scope='Exact same-head/same-tape deterministic bisimulation; no blank-reachability invariant guessed.',
    internal_ordinary_Q_equivalence='Not supplied by the baseline or this transformation.'
)
(OUT/'table-audit.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
