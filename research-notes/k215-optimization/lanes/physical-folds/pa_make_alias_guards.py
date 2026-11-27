from pathlib import Path
import json,itertools,sys
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parent/'formula-encoding'))
import pa_context as e
s=e.s
rows=json.loads((HERE/'pa196-inherited-alias-contexts.json').read_text())['roles'];blocks=json.loads((HERE/'pa196-leaf-entry-minimal-blocks.json').read_text())
result=[]
for r in rows:
 q=r['state'];n=s.subtree(e.tree,r['first_source_prefix']);valid=[];helpers=set()
 for c in r['exact_internal_edge_cases']:
  suffix=c['suffix'];ok=True;used={tuple(z)for branch in c['branches']for z in branch['rows'][1:]}
  for bit,ch in enumerate(n):
   if not s.leaf(ch):continue
   if q==108 and bit==1:
    ok &= suffix.endswith('00' if ch[0]=='CB' else '10');continue
   bs=[z for z in blocks if z['state']==q and z['read']==bit and tuple(z['opcode'])==ch]
   if bs:
    matches=[z for z in bs if suffix.endswith(z['sufficient_suffix'])];ok &=bool(matches)
    for z in matches:used|={tuple(t[:2])for t in z['old_row_sequence'][1:]}
  if ok:valid.append(suffix);helpers|=used
 guards=[]
 for k in range(4):
  for z in itertools.product('01',repeat=k):
   p=''.join(z)
   if any(p.endswith(g)for g in guards):continue
   if sum(v.endswith(p)for v in valid)==2**(3-k):guards.append(p)
 observed=[p for p in e.paths[q]if s.subtree(e.tree,p)==n]
 assert all(any(('1'+p).endswith(g)for g in guards)for p in observed),(q,guards)
 result.append({'state':q,'role_sha256':r['role_sha256'],'source_prefix':r['first_source_prefix'],'leaves':r['metrics']['leaf_occurrences'],'required_suffix_any':guards,'protected_detour_rows':sorted(helpers),'validation':'internal child entry and canonical leaf-action convergence; recurse into child roles; q108 uses inherited explicit rule'})
(HERE/'pa196-allocation-alias-guards.json').write_text(json.dumps({'status':'ALL_BASELINE_OCCURRENCES_PASS','rows':result,'scope':'Local sufficient dispatch/entry conditions. Apply recursively. Canonical primitive runtime contracts and full new-source runtime check remain required.'},indent=2)+'\n')
for r in result:print(r['state'],r['leaves'],r['required_suffix_any'],r['protected_detour_rows'])
