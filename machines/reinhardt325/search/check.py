"""Replay the winning SAT assignment, decoder layout, and raw quotient. Python 3.10+."""
import argparse
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
MACHINE = HERE.parent
TABLE = 'a1f89754cc5442a7fbf7cf5a5b4a76a1f3c3ed0c5cee3d8ad12ec334994f6a17'
PREFIXES = ('1010100101011101','101010010101111','10101001011','1010100110','10101001110','101010011110')
PORTS = {'push':(0,'101010010000'),'copyH':(1,'101010010001'),'copyD':(3,'1010100100101'),
         'cons':(4,'1010100100110'),'incT':(5,'10101001001110'),'copyA':(23,'1010100101001101001110001')}


def sha(binary):
    return hashlib.sha256(binary).hexdigest()


def load(name):
    return json.loads(name.read_bytes())


def read_sat():
    cnf = (HERE/'winning.cnf').read_text(encoding='ascii')
    model = (HERE/'winning.model').read_text(encoding='ascii')
    assert sha(cnf.encode()) == 'f490124d2963db8bbc4a6b9333604214866cb20f0204be509d7d452706cd51df'
    assert sha(model.encode()) == 'abf9c97744fc974301e999fef3557b24bd830f04b81aad374a8983020b012083'
    header, *clause_lines = cnf.splitlines()
    assert header == 'p cnf 883 3062' and len(clause_lines) == 3062
    rows = model.splitlines()
    assert rows.pop(0) == 's SATISFIABLE' and all(row.startswith('v ') for row in rows)
    signed = [int(s) for row in rows for s in row[2:].split()]
    assert signed.pop() == 0 and sorted(abs(s) for s in signed) == list(range(1,884))
    signs = set(signed)
    for line in clause_lines:
        clause = [int(s) for s in line.split()]
        assert clause.pop() == 0 and clause and all(1 <= abs(s) <= 883 for s in clause)
        assert any(s in signs for s in clause)
    return signs


def forest_blocks():
    seen = []
    def walk(node,path):
        if isinstance(node,str):
            k,old = PORTS[node]
            seen.append([k,old,path])
        else:
            a,b = node
            walk(a,path+'0')
            walk(b,path+'1')
    for node,prefix in zip(load(HERE/'forest.json'),PREFIXES,strict=True):
        walk(node,prefix)
    return seen


def compatible_pairs(raw):
    candidates = {}
    for i, a in enumerate(raw):
        for j in range(i+1,len(raw)):
            both = [(x,y) for x,y in zip(a,raw[j]) if x is not None and y is not None]
            if all(x[:2]==y[:2] for x,y in both):
                candidates[i,j] = {tuple(sorted((x[2],y[2]))) for x,y in both if x[2]!=y[2]}
    while True:
        updated = {p:v for p,v in candidates.items() if v <= candidates.keys()}
        if len(updated) == len(candidates):
            return sorted(updated)
        candidates = updated


def number_components(n,pairs):
    leader = list(range(n))
    def root(a):
        while a!=leader[a]:
            a=leader[a]
        return a
    for i,j in pairs:
        leader[root(j)] = root(i)
    dense = {}
    return [dense.setdefault(root(i),len(dense)) for i in range(n)]


def project(raw, mapping, size):
    assert mapping[0] == 0 and set(mapping) == set(range(size))
    to_dense = [*mapping,size]
    rows = {}
    for i, arms in enumerate(raw):
        for b, arm in enumerate(arms):
            if arm is None:
                continue
            w, d, t = arm
            k = (mapping[i],b)
            action = w,d,to_dense[t]
            assert rows.setdefault(k,action) == action
    return rows


def check(mutate):
    cert = load(MACHINE/'physical-certificate.json')
    src = load(MACHINE/'source-and-covered.json')
    meta = load(MACHINE/'quotient.json')
    images = load(HERE/'fold-images.json')
    assert forest_blocks() == cert['blocks'] and cert['compilerCut'] == [0,137,0,525]
    assert len(cert['blocks']) == 525 and src['word'] == cert['emitter'] and src['term'] == cert['gate']
    assert len(src['word']) == 529 and src['source'] == 'modal4_closedvac_j3_mark2_q1_perm1'
    nums = {q:i for i,q in enumerate(meta['rawIDs'])}
    assert list(nums) == sorted(nums) and len(nums) == meta['raw'] == 345
    assert src['final'] == 192 and 192 not in nums
    nums[192] = 345
    raw = [[None,None] for _ in range(345)]
    for q,b,w,d,t in src['live']:
        assert raw[nums[q]][b] is None and b in (0,1) and w in (0,1) and d in (-1,1)
        raw[nums[q]][b] = w,d,nums[t]
    assert len(src['live']) == 667 and all(a is not None or b is not None for a,b in raw)
    assert images['local'] == list(range(345)) and images['freeRatio'] == 1
    assert images['previousSize'] == 326
    project(raw,images['previous'],326)
    pairs = compatible_pairs(raw)
    assert len(pairs) == 149 and pairs == list(map(tuple,images['pairs']))
    signs = read_sat()
    selected = [pair for v,pair in enumerate(pairs,1) if v in signs]
    mapping = number_components(len(raw),selected)
    assert mapping == meta['map'] and meta['size'] == 325
    prescribed = project(raw,mapping,325)
    assert len(prescribed) == 649
    built = []
    for q in range(325):
        for b in range(2):
            w,d,t = prescribed.get((q,b),(b,1,q))
            built.append(f"{q} {b} {w} {'R' if d==1 else 'L'} {t}\n")
    binary = ''.join(built).encode()
    assert sha(binary) == TABLE == meta['sha256']
    assert binary == (MACHINE/'machine.tm').read_bytes()
    def agrees(physical_rows):
        for q,arms in enumerate(raw):
            for b,arm in enumerate(arms):
                if arm is not None:
                    w,d,t = arm
                    endpoint = 325 if t == 345 else mapping[t]
                    if physical_rows[mapping[q],b] != (w,d,endpoint):
                        return False
        return True
    decoded = {}
    for line in binary.decode('ascii').splitlines():
        q,b,w,d,t = line.split()
        decoded[int(q),int(b)] = int(w), (1 if d=='R' else -1),int(t)
    assert agrees(decoded)
    if mutate:
        for (q,b),(w,d,t) in prescribed.items():
            for w2,d2,t2 in ((w^1,d,t),(w,-d,t),(w,d,(t+1)%326)):
                changed = decoded.copy()
                changed[q,b] = w2,d2,t2
                assert not agrees(changed)
        unused, = set(decoded) - set(prescribed)
        assert unused == (109,0)
        w,d,t = decoded[unused]
        assert agrees({**decoded,unused:(w^1,d,t)})
        # Clearing a required identification invalidates either a clause or the final cardinality.
        altered = [pair for pair in selected if pair != selected[0]]
        if number_components(345,altered) == mapping:
            # Remove the entire connected component's links rather than one redundant edge.
            altered = [pair for pair in selected if mapping[pair[0]]!=mapping[selected[0][0]]]
        assert number_components(345,altered) != mapping
    print(f'3062 clauses satisfied, {len(pairs)} compatibility variables, {len(selected)} positive pairs, '
          '345 raw states, 325 given by the SAT assignment, 649 constrained physical arms. '
          'Literal transition table matches.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    p = argparse.ArgumentParser()
    p.add_argument('--mutation-test',action='store_true')
    check(p.parse_args().mutation_test)

