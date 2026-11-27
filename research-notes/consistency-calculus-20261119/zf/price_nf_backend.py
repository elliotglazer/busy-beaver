"""Bounded structural price of NF197 donor decoding for the ZF nip source.

This is not a simulation certificate. The NF countdown phase restrictions,
implicit halt convention, register ordering, and blank bootstrap are different.
In particular, the synthetic CH leaf below is only a size placeholder.
"""
from pathlib import Path
import importlib.util, zipfile, json, hashlib
from functools import lru_cache

R = Path(__file__).resolve().parent
P = R.parent
S = Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/emitter-sharing/source_language.py')
spec = importlib.util.spec_from_file_location('sl', S)
s = importlib.util.module_from_spec(spec)
spec.loader.exec_module(s)
with zipfile.ZipFile(P/'review/NF_AxCount_197_Verification.zip') as z:
    nf_raw = z.read('NF_AxCount_197/source.sites.json')
    table_raw = z.read('NF_AxCount_197/candidate.tm')
nf_rows = json.loads(nf_raw)
nf_tree = s.tree(nf_rows)
zf_rows = json.loads((R/'nip-return207-0.sites.json').read_bytes())
zf_tree = s.tree(zf_rows)
T = {}
for line in table_raw.decode().splitlines():
    if not line or line.startswith('#'): continue
    q, b, w, d, t = line.split()
    T[q, int(b)] = (int(w), 1 if d == 'R' else -1, t)

donors = {}
def collect(n, q):
    donors.setdefault(n, q)
    if not s.leaf(n) and all(T[q,b][:2] == (b,1) for b in (0,1)):
        collect(n[0], T[q,0][2])
        collect(n[1], T[q,1][2])
collect(nf_tree, 'd:0')
missing = set()
def coverage(n):
    if n in donors: return
    if s.leaf(n): missing.add(n); return
    coverage(n[0]); coverage(n[1])
coverage(zf_tree)
if missing:
    report = {
        'status':'DIRECT_PURE_DONOR_ASSEMBLY_UNSUPPORTED',
        'measured_candidate_states':None,
        'missing_leaf_roles':sorted(missing),
        'matched_donor_subtrees':len(donors),
        'nf_table_sha256':hashlib.sha256(table_raw).hexdigest(),
        'nf_source_sha256':hashlib.sha256(nf_raw).hexdigest(),
        'reason':'These source leaf roles occur only inside fused NF decoder parents, or are absent. A generic leaf adapter and compatible countdown address discipline are needed before whole-source pricing is meaningful.',
        'further_obstacles':['ZF has explicit CH; NF halts through a special decrement pattern.','ZF source has six-zero address runs; the published NF physical interface excludes them.','Register conventions, all interior calls, and blank startup remain to be reconciled.']
    }
    (R/'nf-backend-price-receipt.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))
    raise SystemExit(0)
reverse = {(T[q,0],T[q,1]):q for q,b in T if b == 0 and q != 'd:0'}
fresh = []
used = set()
def assemble(n):
    if n in donors:
        used.add(donors[n])
        return donors[n]
    if s.leaf(n):
        assert n == ('CH',None), n
        arcs = ((0,1,'halt'), (1,1,'halt'))
    else:
        a,b = assemble(n[0]),assemble(n[1])
        arcs = ((0,1,a),(1,1,b))
    if arcs in reverse: return reverse[arcs]
    q = 'zf-price:' + str(len(fresh))
    fresh.append(q)
    T[q,0],T[q,1] = arcs
    reverse[arcs] = q
    return q
root = assemble(zf_tree)
T['d:0',0],T['d:0',1] = T[root,0],T[root,1]
seen = set()
todo = ['k:64']
while todo:
    q = todo.pop()
    if q == 'halt' or q in seen: continue
    seen.add(q)
    todo.extend(T[q,b][2] for b in (0,1))
report = {
    'status':'STRUCTURAL_PRICE_ONLY_NOT_A_CORRECT_CANDIDATE',
    'nf_table_sha256':hashlib.sha256(table_raw).hexdigest(),
    'nf_source_sha256':hashlib.sha256(nf_raw).hexdigest(),
    'zf_source_sha256':hashlib.sha256((R/'nip-return207-0.sites.json').read_bytes()).hexdigest(),
    'nf_original_states':len({q for q,b in T if not q.startswith('zf-price:')}),
    'zf_source_metrics':s.metrics(zf_tree),
    'matched_donor_subtrees':len(donors),
    'new_pair_states_before_trim':len(fresh),
    'reachable_states':len(seen),
    'reachable_new_states':len([q for q in seen if q.startswith('zf-price:')]),
    'reachable_nf_states':len([q for q in seen if not q.startswith('zf-price:')]),
    'remaining_obligations':[
        'ZF uses explicit CH while NF uses an implicit exceptional decrement halt.',
        'ZF addresses include six consecutive zero bits; published NF interface excludes six.',
        'NF logical register storage and ordering must be reconciled with the ZF source.',
        'Transferred donor aliases require complete new source and interior-call validation.',
        'Literal blank startup and ordinary consistency comparison are unproved for this assembly.'
    ]
}
(R/'nf-backend-price-receipt.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
