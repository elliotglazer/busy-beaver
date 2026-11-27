"""Narrow direct-fold screen for newly changed K214 decoder rows."""
from pathlib import Path
import sys,json,time,itertools,hashlib
H=Path(__file__).resolve().parent;L=H.parents[1];sys.dont_write_bytecode=True
sys.path[:0]=[str(L/'formula-encoding/pa196-backend'),str(L/'integration')]
import baseline as e
import allocate_pa196 as a
source=H/'witness-identity.sites.json';parent=H/'allocate-witness-identity-v2/candidate.native.tm'
tree=e.s.tree(json.loads(source.read_text()));raw=parent.read_bytes();T=e.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n'))
groups,paths=e.b.decoder_map(T,tree);qs=sorted({q for q,b in T});qby={p:q for q,ps in paths.items()for p in ps}
engine=json.loads((L/'physical-folds/pa196-normalized-runtime-rows.json').read_text())
protected={(r['q'],r['read']):(r['write'],r['direction'],r['target'])for r in engine.get('rows',engine.get('protected_rows'))}
protected.update({(r['q'],r['read']):(r['write'],r['direction'],r['target'])for r in json.loads((e.HERE/'native-box-protected-rows.json').read_text())['rows']})
expect={}
for q,ps in paths.items():
 for p in ps:
  n=e.s.subtree(tree,p)
  for b,ch in enumerate(n):
   if not e.s.leaf(ch):expect[q,p,b]=a.edge(T,q,p,b)[0]
changed={r[0]for r in json.loads((H/'allocate-witness-identity-v2/allocation.json').read_text())['changed_rows']}
start=time.monotonic();tested=0;local=0;found=[]
for drop in sorted(changed):
 if drop in (74,84,254)or any(k[0]==drop or act[2]==drop for k,act in protected.items()):continue
 for keep in qs:
  if keep==drop:continue
  pi=lambda q:keep if q==drop else q
  N={(q,b):(w,d,pi(z))for(q,b),(w,d,z)in T.items()if q!=drop};tested+=1
  good=True
  for p in paths.get(drop,[]):
   node=e.s.subtree(tree,p)
   for b,ch in enumerate(node):
    if e.s.leaf(ch):good &= N[keep,b]==T[drop,b]
    else:good &= a.edge(N,keep,p,b)[0]==pi(expect[drop,p,b])
    if not good:break
   if not good:break
  if not good:continue
  local+=1
  try:g,ps=e.b.decoder_map(N,tree)
  except(ValueError,KeyError):continue
  now={p:q for q,pp in ps.items()for p in pp}
  if any(now.get(p)!=pi(q)for p,q in qby.items()):continue
  if any(N[pi(q),b]!=T[q,b]for p,q in qby.items()for b,ch in enumerate(e.s.subtree(tree,p))if e.s.leaf(ch)):continue
  data=e.b.table_bytes(N,start=74);name=f'witness-fold-{drop}-{keep}.native.tm';(H/name).write_bytes(data)
  found.append({'drop':drop,'keep':keep,'file':name,'states':len(N)//2,'sha256':hashlib.sha256(data).hexdigest()})
out={'changed_states':sorted(changed),'pairs':tested,'local_passes':local,'found':found,'seconds':time.monotonic()-start,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'parent_sha256':hashlib.sha256(raw).hexdigest(),'scope':'Newly changed decoder-state direct redirects only. Protected engine/native-box rows, exact full prefix map and leaf actions checked. No full runtime/startup or acceptance claimed.'}
(H/'fold-witness-layout-result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
