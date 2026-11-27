from pathlib import Path
import sys,json,hashlib,time,itertools
HERE=Path(__file__).resolve().parent;L=HERE.parents[1]
sys.path[:0]=[str(L/'formula-encoding/pa196-backend'),str(L/'integration')]
import baseline as e
import allocate_pa196 as alloc
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=L/'integration/q195/q-binary-unguarded.sites.json';parent=L/'q-machine/binary-unguarded-allocation/candidate.native.tm'
tree=e.s.tree(json.loads(source.read_text()));raw=parent.read_bytes();T=e.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n'))
groups,paths=e.b.decoder_map(T,tree);qby={p:q for q,ps in paths.items()for p in ps};qs=sorted({q for q,b in T})
protected={}
engine=json.loads((L/'physical-folds/pa196-normalized-runtime-rows.json').read_text())
for r in engine.get('rows',engine.get('protected_rows',[])):
 key=r['q'],r['read']
 if key in T:protected[key]=T[key]
for r in json.loads((e.HERE/'native-box-protected-rows.json').read_text())['rows']:protected[r['q'],r['read']]=T[r['q'],r['read']]
boot=json.loads((L/'q-machine/binary-formula-n-allocation/startup.json').read_text());assert all(T[tuple(k)]==e.T[tuple(k)] for k in boot['used_rows'])
for key in boot['used_rows']:protected[tuple(key)]=T[tuple(key)]
expect={}
for q,ps in paths.items():
 for p in ps:
  n=e.s.subtree(tree,p)
  for bit,ch in enumerate(n):
   if not e.s.leaf(ch):expect[q,p,bit]=alloc.edge(T,q,p,bit)[0]
pairs=[]
for q,r in itertools.combinations(sorted(groups),2):
 if len(groups[q])!=1 or len(groups[r])!=1:continue
 n,m=next(iter(groups[q])),next(iter(groups[r]))
 for bit in(0,1):
  if T[q,1-bit]!=T[r,1-bit]or T[q,bit]==T[r,bit]:continue
  if e.s.leaf(n[bit])or e.s.leaf(m[bit]):continue
  for keep,drop in((q,r),(r,q)):
   if drop in(74,84,254)or(keep,bit)in protected or any(k[0]==drop or act[2]==drop for k,act in protected.items()):continue
   pairs.append((keep,drop,bit))
started=time.monotonic();tested=0;localpasses=0;found=[];capped=False
for keep,drop,bit in pairs:
 pi=lambda q:keep if q==drop else q
 initial={(q,b):(w,d,pi(z))for(q,b),(w,d,z)in T.items()if q!=drop}
 for selector in qs:
  if time.monotonic()-started>18:capped=True;break
  if selector==drop:continue
  N=dict(initial);N[keep,bit]=(bit,-1,selector);tested+=1
  if any(N.get(k)!=act for k,act in protected.items()):continue
  if any(alloc.edge(N,keep,p,b)[0]!=pi(expect[q,p,b]) for q in(keep,drop)for p in paths[q]for b in(0,1)if(q,p,b)in expect):continue
  localpasses+=1
  try:g,ps=e.b.decoder_map(N,tree)
  except(ValueError,KeyError):continue
  now={p:q for q,pp in ps.items()for p in pp}
  if any(now.get(p)!=pi(q)for p,q in qby.items()):continue
  if any(N[pi(q),b]!=T[q,b]for p,q in qby.items()for b,ch in enumerate(e.s.subtree(tree,p))if e.s.leaf(ch)):continue
  data=e.b.table_bytes(N,start=74);out=HERE/f'unguarded-{keep}-{drop}-{bit}-{selector}';out.mkdir(exist_ok=False);(out/'candidate.native.tm').write_bytes(data)
  item={'keep':keep,'drop':drop,'branch':bit,'selector':selector,'states':len(N)//2,'sha256':hashlib.sha256(data).hexdigest(),'path':str(out),'all_prefixes_bound':len(qby),'leaf_actions_unchanged':True,'protected_runtime_rows_unchanged':True}
  (out/'receipt.json').write_text(json.dumps(item,indent=2)+'\n');found.append(item)
  if len(found)>=2:break
 if capped or len(found)>=2:break
report={'status':'CANDIDATES_REQUIRE_RUNTIME'if found else'BOUNDED_NO_CONTEXT_FOLD','parent_sha256':sha(parent),'source_sha256':sha(source),'protected_rows':len(protected),'pairs':len(pairs),'tested':tested,'local_passes':localpasses,'found':found,'capped':capped,'seconds':time.monotonic()-started}
(HERE/'unguarded-context-fold-result.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
