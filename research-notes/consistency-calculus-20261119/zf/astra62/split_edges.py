import json
from pathlib import Path
from hashlib import sha256

root = Path(__file__).resolve().parent
source = (root.parent / 'zf-source-sites.json').read_bytes()
rows = json.loads(source)
intervals = {}
for i, (p, op, n) in enumerate(rows):
    for j in range(len(p) + 1):
        v = intervals.setdefault(p[:j], [i, i])
        v[1] = i
edges = []
for i, (p, op, n) in enumerate(rows):
    targets = []
    if op in ('CD', 'CB', 'CC'):
        bit = '1' if op == 'CC' else '0'
        count = 1 if op == 'CD' else n
        target = 0
        for j in reversed(range(len(p))):
            if p[j] == bit:
                count -= 1
                if count == 0:
                    low, high = intervals[p[:j]]
                    target = low if op == 'CC' else (high + 1) % len(rows)
                    break
        targets.append(target)
    if op in ('CD', 'CI'):
        targets.append((i + 1) % len(rows))
    if 4328 in targets:
        edges.append([i, p, op, n, targets])
assert [row[0] for row in edges] == [4221, 4301, 4325]
print(json.dumps({'source_sha256': sha256(source).hexdigest(), 'return_predecessors': edges}, indent=2))

