"""Bounded K214 merger using existing context selectors on both branches."""
from pathlib import Path
from collections import defaultdict
import sys,json,time,itertools,hashlib
H=Path(__file__).resolve().parent;L=H.parents[1];sys.dont_write_bytecode=True
sys.path[:0]=[str(L/'formula-encoding/pa196-backend'),str(L/'integration')]
import baseline as e
import allocate_pa196 as a
source=L/'formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json'
parent=L/'emitter-sharing/unfold1305-214/candidate.native.tm'
tree=e.s.tree(json.loads(source.read_text()));raw=parent.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='a5bcfb8b3dd9462719840c494665213fcbf4f1393584e3ef3e605bb6c21f01bf'
T=e.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n'))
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
ordinary={q:next(iter(ns)) for q,ns in groups.items()if len(ns)==1}
pairs=[]
for keep,drop in itertools.permutations(sorted(ordinary),2):
 if drop in(74,84,254)or keep in(74,84):continue
 if any(k[0]==drop or act[2]==drop for k,act in protected.items()):continue
 if any((keep,b)in protected for b in (0,1)):continue
 n,m=ordinary[keep],ordinary[drop]
 if any(e.s.leaf(c)for c in(*n,*m)):continue
 if any(T[keep,b]==T[drop,b]for b in (0,1)):continue
 pairs.append((keep,drop))
start=time.monotonic();deadline=start+25;tested=0;passingbranches=0;combos=0;full=0;found=[];done=0
for keep,drop in pairs:
 if time.monotonic()>deadline:break
 pi=lambda q:keep if q==drop else q
 base={(q,b):(w,d,pi(z))for(q,b),(w,d,z)in T.items()if q!=drop}
 opts=[]
 for bit in (0,1):
  bo=[]
  for selector in qs:
   if selector in(keep,drop):continue
   N=dict(base);N[keep,bit]=(bit,-1,selector);tested+=1
   good=True
   for oldq in(keep,drop):
    for p in paths[oldq]:
     if a.edge(N,keep,p,bit)[0]!=pi(expect[oldq,p,bit]):good=False;break
    if not good:break
   if good:bo.append(selector);passingbranches+=1
  opts.append(bo)
  if not bo:break
 if len(opts)==2:
  for x,y in itertools.product(*opts):
   combos+=1;N=dict(base);N[keep,0]=(0,-1,x);N[keep,1]=(1,-1,y)
   try:g,ps=e.b.decoder_map(N,tree)
   except(ValueError,KeyError):continue
   now={p:q for q,pp in ps.items()for p in pp}
   if any(now.get(p)!=pi(q)for p,q in qby.items()):continue
   if any(N[pi(q),bit]!=T[q,bit]for p,q in qby.items()for bit,ch in enumerate(e.s.subtree(tree,p))if e.s.leaf(ch)):continue
   full+=1;data=e.b.table_bytes(N,start=74);name=f'two-branch-{keep}-{drop}-{x}-{y}.native.tm';(H/name).write_bytes(data)
   found.append({'keep':keep,'drop':drop,'selectors':[x,y],'file':name,'sha256':hashlib.sha256(data).hexdigest(),'states':len(N)//2})
   if len(found)>=4:break
 done+=1
 if len(found)>=4:break
out={'pairs_total':len(pairs),'pairs_completed':done,'selector_tests':tested,'passing_branches':passingbranches,'combinations':combos,'full_prefix_passes':full,'found':found,'seconds':time.monotonic()-start,'budget_stop':done<len(pairs),'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'table_sha256':hashlib.sha256(raw).hexdigest(),'scope':'Both branches may use independent existing backward context selectors. Fixed engine and native-box rows preserved, full exact prefixes and unchanged leaf actions on any saved candidate. No runtime/startup or acceptance claim.'}
(H/'two-branch-context-fold-result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True)
