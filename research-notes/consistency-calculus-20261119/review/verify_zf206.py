"""Independent INITIAL-FRAME audit. This is not a whole-run certificate.

The cb047c... candidate was rejected by the full primitive checker at site43.
Passing the checks in this file alone does not certify a machine reduction.

The finite decoder checks cover arbitrary exterior tapes: every read and write
must stay in the explicitly supplied patch. Whole-run adequacy additionally
uses the published source-frame invariant, reviewed in the companion note.
"""
from pathlib import Path
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ZF = HERE.parent / 'zf'

def table(path):
    rows = {}
    for line in path.read_text().splitlines():
        if not line.strip() or line.startswith('#'):
            continue
        q, b, w, d, t = line.split()
        key = int(q), int(b)
        assert key not in rows and d in ('L', 'R')
        rows[key] = int(w), (-1 if d == 'L' else 1), int(t)
    return rows

literal207 = table(ZF / 'baseline/data/zf207.tm')
native_labels = [q for q in range(210) if q not in (126, 178)]
baseline = {(native_labels[q], b): (w, d, native_labels[t])
            for (q, b), (w, d, t) in literal207.items()}
literal206_path = ZF / 'contextual206.tm'
literal206 = table(literal206_path)
new_labels = [q for q in native_labels if q != 102]
candidate = {(new_labels[q], b): (w, d, new_labels[t])
             for (q, b), (w, d, t) in literal206.items()}
expected = {(q, b): (w, d, 55 if t == 102 else t)
            for (q, b), (w, d, t) in baseline.items() if q != 102}
assert candidate == expected, 'Not the specified 102-to-55 fold'
assert len(literal206) == 412
assert {q for q, b in literal206} == set(range(206))
assert all(b in (0, 1) and w in (0, 1) and t <= 206
           for (q, b), (w, d, t) in literal206.items())

# Independently recover the runtime/decoder partition from the earlier table.
old209 = table(ZF / 'baseline/data/zf209.tm')
outside, todo = set(), [0]
while todo:
    q = todo.pop()
    if q in outside or q in (74, 209):
        continue
    outside.add(q)
    todo.extend(old209[q, b][2] for b in (0, 1))
decoder = {q for q in range(209) if q not in outside
           and all(old209[q, b][2] != q for b in (0, 1))}
decoder -= {126, 178}
assert {74, 102, 55} <= decoder
entrances = [(q, b, t) for (q, b), (_, _, t) in baseline.items()
             if q not in decoder and t in decoder]
assert entrances and all(t == 74 for q, b, t in entrances), entrances
assert all(candidate[key] == value for key, value in baseline.items()
           if key[0] not in decoder), 'Runtime changed'

source = (ZF / 'baseline/ProofSources/M207/SourceTreeData.lean').read_text()
nodes = {}
for line in source.splitlines():
    if match := re.fullmatch(r'def node(\d+) : Tree := \.node (\d+) node(\d+) node(\d+)', line):
        i, size, left, right = map(int, match.groups())
        nodes[i] = size, left, right
    elif match := re.fullmatch(r'def node(\d+) : Tree := \.leaf (.+)', line):
        nodes[int(match[1])] = match[2]
root = int(re.search(r'def sourceTree : Tree := node(\d+)', source)[1])
paths = []
def visit(node, path):
    item = nodes[node]
    if isinstance(item, str):
        paths.append(path)
        return 1
    size, left, right = item
    actual = visit(left, path + (0,)) + visit(right, path + (1,))
    assert size == actual
    return actual
assert visit(root, ()) == 4341
assert max(map(len, paths)) == 38

footprints = {'baseline': set(), 'candidate': set()}
max_steps = {'baseline': 0, 'candidate': 0}
def decoder_run(tab, patch, name):
    tape = patch.copy()
    q, head = 74, 0
    for steps in range(1, 121):
        assert head in tape, (name, 'read outside patch', head)
        footprints[name].add(head)
        w, move, q = tab[q, tape[head]]
        tape[head] = w
        head += move
        if q not in decoder:
            max_steps[name] = max(max_steps[name], steps)
            return q, head, tape
    raise AssertionError((name, 'decoder did not exit'))

for path in paths:
    # Gap and register bits at offset >=48 are arbitrary and never accessed.
    patch = {i: 0 for i in range(-1, 48)}
    patch[-1] = 1
    patch.update(enumerate(path))
    assert decoder_run(baseline, patch, 'baseline') == decoder_run(candidate, patch, 'candidate')
assert all(max(footprints[name]) < 48 for name in footprints)

def startup(tab):
    q, head, ones = 0, 0, set()
    for _ in range(58616):
        w, move, q = tab[q, int(head in ones)]
        if w:
            ones.add(head)
        else:
            ones.discard(head)
        head += move
    return q, head, ones

ref = startup(baseline)
got = startup(candidate)
assert ref == got, 'Full blank-start configuration differs'
q, head, ones = ref
assert q == 74 and head - 1 in ones
assert all(int(head + i in ones) == bit for i, bit in enumerate(paths[25]))
assert all(head + i not in ones for i in range(len(paths[25]), 48))
assert head + 48 in ones

report = {
    'candidate': str(literal206_path),
    'candidate_sha256': hashlib.sha256(literal206_path.read_bytes()).hexdigest(),
    'baseline207_sha256': hashlib.sha256((ZF / 'baseline/data/zf207.tm').read_bytes()).hexdigest(),
    'working_states': 206, 'transition_rows': 412,
    'exact_native_edit': 'remove 102; redirect targets 102 to 55; retain all remaining rows',
    'decoder_entrances': entrances,
    'complete_source_paths_checked': len(paths),
    'max_path_length': max(map(len, paths)),
    'decoder_footprints': {k: [min(v), max(v)] for k, v in footprints.items()},
    'max_decoder_steps': max_steps,
    'arbitrary_exterior_tapes_covered': True,
    'startup_steps_each': 58616,
    'startup_full_configuration_equal': True,
    'initial_source_pc': 25,
    'initial_native_state': q,
    'initial_head': head,
    'initial_tape_ones': len(ones),
    'initial_tape_sha256': hashlib.sha256(json.dumps(sorted(ones)).encode()).hexdigest(),
    'is_accepted': False,
    'status': 'initial frames pass; this is insufficient because interior decoder calls also occur',
}
full_path = ZF / 'contextual-full-runtime.json'
if full_path.exists():
    full = json.loads(full_path.read_text())
    if full.get('candidate_sha256') == report['candidate_sha256']:
        report['whole_primitive_check'] = full['status']
        report['whole_primitive_failures'] = full.get('failures', [])
        if full['status'] == 'FAIL':
            report['status'] = 'REJECTED: full primitive check fails despite initial-frame passes'
(HERE / 'zf206-independent-receipt.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
