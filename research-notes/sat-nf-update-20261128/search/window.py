"""Prove incoming-edge redirects by synchronous bisimulation over tape windows."""
from collections import defaultdict, deque
from pathlib import Path
import json
import sys

d = Path(__file__).resolve().parent
lines = (d / 'candidate.tm').read_text().splitlines()
start = lines[0].split()[-1]
rows = [line.split() for line in lines[1:] if line.strip()]
states = sorted({q for q, *_ in rows})
table = {(q, int(b)): (int(w), direction, t) for q,b,w,direction,t in rows}
r = int(sys.argv[1])
mid = 1 << r
mask = (mid * mid * 2) - 1
def step(v, w, direction):
    v = (v | mid) if w else (v & ~mid)
    if direction == 'R':
        return (v >> 1, (v >> 1) | (mask ^ (mask >> 1)))
    return ((v << 1) & mask, ((v << 1) & mask) | 1)

work = deque([(start,0)])
seen = set(work)
windows = defaultdict(set)
while work:
    q,v = work.popleft()
    b = int(bool(v & mid))
    w,direction,t = table[q,b]
    if t == 'halt':
        continue
    for u in step(v,w,direction):
        windows[q,b].add(u)
        if (t,u) not in seen:
            seen.add((t,u))
            work.append((t,u))

def valid(p,t,vs):
    todo = [(p,t,v) for v in vs]
    visited = set()
    while todo:
        a,b,v = todo.pop()
        if a == b or (a,b,v) in visited:
            continue
        if 'halt' in (a,b):
            return False
        visited.add((a,b,v))
        c = int(bool(v & mid))
        w,o,n = table[a,c]
        h,k,m = table[b,c]
        if (w,o) != (h,k):
            return False
        if n != m:
            todo.extend((n,m,u) for u in step(v,w,o))
    return True

choices = {}
for edge,vs in windows.items():
    p = table[edge][2]
    choices[edge] = [t for t in states if p != t and valid(p,t,vs)]
deletions = {}
for p in states:
    incoming = [edge for edge in windows if edge[0] != p and table[edge][2] == p]
    if p != start and all(choices[e] for e in incoming):
        deletions[p] = {str(e):choices[e] for e in incoming}
report = dict(radius=r, visited=len(seen),redirectable=sum(bool(c) for c in choices.values()),deletions=deletions,choices={str(e):v for e,v in choices.items() if v})
(d/f'window-{r}.json').write_text(json.dumps(report,indent=2))
print({k:report[k] for k in ('radius','visited','redirectable','deletions')})
