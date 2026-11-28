import hashlib
import json
from collections import deque
from pathlib import Path

lane = Path(__file__).resolve().parent
source = lane.parent / 'b-bb100000-20261127'
def literal(path, pin):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == pin
    records = []
    for i, line in enumerate(raw.splitlines()):
        state, read, write, direction, target = line.split()
        assert (int(state), int(read)) == divmod(i, 2)
        assert write in (b'0', b'1') and direction in (b'L', b'R')
        records.append((int(write), 1 if direction == b'R' else -1, int(target)))
    assert not len(records)%2 and all(0 <= t <= len(records)//2 for _, _, t in records)
    return records

donor = literal(source/'q_small.tm','3972a11ae461797c603c98e3ce8df5eca83d298c3c3eaf9784f37df3c9731d0a')
output = literal(lane/'q75239.tm','4651035fa13d10c1c78c2c92989f5e2629ee4a633de9c8b7bc915b6eae70c8a5')
mapping = json.loads((lane/'map.json').read_bytes())
assert mapping[0] == 0 and mapping[-1] == len(output)//2
assert set(mapping[:-1]) == set(range(len(output)//2))
layout = json.loads((source/'q_small.json').read_bytes())['layout']
width = 9
# The leftmost physical tape cell is the *highest* bit here (opposite the generator).
seen = [0] * (len(donor)//2)
work = deque()
def add(q, patch):
    if not (seen[q] >> patch & 1):
        seen[q] |= 1 << patch
        work.append((q, patch))
add(0, 0)
for v in range(512):
    add(layout['phase'], v)
checks = 0
while work:
    q, env = work.popleft()
    read = (env >> 4) & 1
    write, direction, dst = donor[2*q+read]
    assert output[2*mapping[q]+read] == (write,direction,mapping[dst])
    checks += 1
    if dst == len(seen):
        continue
    center = (env & 495) | (write << 4)
    if direction == 1:
        left = (center << 1) & 511
        add(dst, left)
        add(dst, left|1)
    else:
        right = center >> 1
        add(dst, right)
        add(dst, right|256)
# Exact origin blank replay, plus finite replay from additional canonical phase shapes.
def replay(q, pos, tape, steps):
    newq = mapping[q]
    for step in range(steps):
        bit = int(pos in tape)
        w,d,dst = donor[2*q+bit]
        w2,d2,newq = output[2*newq+bit]
        assert (w,d,mapping[dst]) == (w2,d2,newq)
        (tape.add if w else tape.discard)(pos)
        pos += d
        q = dst
        if q == len(seen):
            break
    return q,pos,tape
q,pos,tape=replay(0,0,set(),layout['initializer'])
expected = set(layout['immutable'])
home = layout['home']
expected.update(home-3-i for i in range(layout['header_width']) if layout['last_address']>>i & 1)
expected.update(home+2*i+1 for i in range(layout['stacks']+1))
assert (q,pos,tape)==(layout['phase'],layout['head'],expected)
replay(q,pos,tape.copy(),100000)
# Fixed table of 9-cell patterns admitted at each old control, packaged for use as a finite predicate.
cert = b''.join(patterns.to_bytes(64,'little') for patterns in seen)
(lane/'windows.bin').write_bytes(cert)
data=dict(status='PASS',source_states=len(donor)//2,target_states=len(output)//2,pattern_pairs=checks,source_phase=q,target_phase=mapping[q],initializer_steps=layout['initializer'],post_initializer_replay=100000,initializer_full_tape=True,window_certificate_sha256=hashlib.sha256(cert).hexdigest())
(lane/'verification.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
print(data)


