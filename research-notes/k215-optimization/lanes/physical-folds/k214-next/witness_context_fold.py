from pathlib import Path
from collections import defaultdict
import sys,json,hashlib,time,itertools
HERE=Path(__file__).resolve().parent;P=HERE.parents[1];sys.path[:0]=[str(P/'formula-encoding/pa196-backend'),str(P/'integration')]
import baseline as e
import allocate_pa196 as a
source=HERE/'witness-identity.sites.json';tree=e.s.tree(json.loads(source.read_text()));parent=HERE/'allocate-witness-identity-v2/candidate.native.tm';raw=parent.read_bytes();T=e.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n'));groups,paths=e.b.decoder_map(T,tree);qby={p:q for q,ps in paths.items()for p in ps};qs=sorted({q for q,b in T});engine=json.loads((P/'physical-folds/pa196-normalized-runtime-rows.json').read_text());engine_rows=engine.get('rows',engine.get('protected_rows'));protected={(r['q'],r['read']):(r['write'],r['direction'],r['target'])for r in engine_rows};protected.update({(r['q'],r['read']):(r['write'],r['direction'],r['target'])for r in json.loads((e.HERE/'native-box-protected-rows.json').read_text())['rows']})
expect={}
for q,ps in paths.items():
 for p in ps:
  n=e.s.subtree(tree,p)
  for b,ch in enumerate(n):
   if not e.s.leaf(ch):expect[q,p,b]=a.edge(T,q,p,b)[0]
pairs=[]
for q,r in itertools.combinations(sorted(groups),2):
 if len(groups[q])!=1 or len(groups[r])!=1 or not {q,r}&{1340,1348,1352}:continue
 n,m=next(iter(groups[q])),next(iter(groups[r]))
 for b in [0,1]:
  if T[q,1-b]!=T[r,1-b] or T[q,b]==T[r,b]:continue
  if e.s.leaf(n[b])or e.s.leaf(m[b]):continue
  for keep,drop in [(q,r),(r,q)]:
   if drop in(74,84,254)or(keep,b)in protected or any(k[0]==drop or act[2]==drop for k,act in protected.items()):continue
   pairs.append((keep,drop,b))
started=time.monotonic();tested=0;localpasses=0;found=[]
for keep,drop,b in pairs:
 pi=lambda q:keep if q==drop else q
 base={(q,bit):(w,d,pi(z))for(q,bit),(w,d,z)in T.items()if q!=drop}
 for selector in qs:
  if selector==drop:continue
  N=dict(base);N[keep,b]=(b,-1,selector);tested+=1
  if any(N.get(k)!=act for k,act in protected.items()):continue
  good=True
  for q in(keep,drop):
   for p in paths[q]:
    for bit in [0,1]:
     if (q,p,bit)in expect and a.edge(N,keep,p,bit)[0]!=pi(expect[q,p,bit]):good=False;break
    if not good:break
   if not good:break
  if not good:continue
  localpasses+=1
  try:g,ps=e.b.decoder_map(N,tree)
  except(ValueError,KeyError):continue
  now={p:q for q,pp in ps.items()for p in pp}
  if any(now.get(p)!=pi(q)for p,q in qby.items()):continue
  good=True
  for p,q in qby.items():
   n=e.s.subtree(tree,p)
   for bit,ch in enumerate(n):
    if e.s.leaf(ch) and N[pi(q),bit]!=T[q,bit]:good=False;break
   if not good:break
  if not good:continue
  data=e.b.table_bytes(N,start=74);out=HERE/f'context-fold-{keep}-{drop}-{b}-{selector}';out.mkdir(exist_ok=False);(out/'candidate.native.tm').write_bytes(data);r={'keep':keep,'drop':drop,'branch':b,'selector':selector,'states':len(N)//2,'sha256':hashlib.sha256(data).hexdigest(),'source':str(source),'parent_sha256':hashlib.sha256(raw).hexdigest(),'all_prefixes_bound':len(qby),'leaf_actions_unchanged':True,'protected_runtime_rows_unchanged':True,'scope':'Prefix-and-leaf candidate only; full independent runtime replay required'};(out/'receipt.json').write_text(json.dumps(r,indent=2)+'\n');found.append(r);print('FOUND',json.dumps(r),flush=True)
  if len(found)>=10:break
 if len(found)>=10:break
report={'parent_sha256':hashlib.sha256(raw).hexdigest(),'pairs':len(pairs),'tested':tested,'local_passes':localpasses,'found':found,'seconds':time.monotonic()-started};(HERE/'witness-context-fold-result.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
