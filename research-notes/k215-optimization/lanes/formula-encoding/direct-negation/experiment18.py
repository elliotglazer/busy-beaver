from pathlib import Path
import sys,json,hashlib,time
HERE=Path(__file__).resolve().parent;PA=HERE.parent/'pa196-backend'
sys.path[:0]=[str(PA),str(HERE.parent/'pair-reverse')]
import baseline as e
from experiment import local_cfg,run,cantor
n=e.sp.serial([e.N['node46'],('CI',7),('CI',7),e.N['node63']])
oldn=e.sp.serial([e.mac['F'],e.mac['I']])
print('new',len(e.flat(n)),e.s.metrics(n),'old',len(e.flat(oldn)),flush=True)
cfg=local_cfg(n);count=0
for a in range(25):
 for w in [0,1,7,40]:
  regs=[11,a,w,13,17,19,0,0,23];got,steps=run(cfg,regs);want=list(regs);want[1]=4*cantor(a,1)
  assert got==want,(a,w,got,want);count+=1
print('bounded macro PASS',count,flush=True)
records=[]
for basename in ['pa-round2-0-0-h5swap.json','pa-round2-1-0-h5swap.json']:
 raw=(PA/basename).read_bytes();tree=e.s.tree(json.loads(raw));tokens=e.tokenize(tree,503,4209);spans=[]
 for i,(name,lo,hi)in enumerate(tokens[:-1]):
  if name=='F'and tokens[i+1][0]=='I':spans.append((lo,tokens[i+1][2]))
 assert all(hi-lo==47 for lo,hi in spans)
 edits={x:n for x in spans};new=e.sp.apply_closed_splices(tree,edits);ro=e.s.sites(tree);rn=e.s.sites(new);go=e.s.graph_intervals(ro);gn=e.s.graph_intervals(rn)
 def mapped(i):return i-29*sum(hi<=i for lo,hi in spans)
 unchanged=0
 for i,(op,dests)in enumerate(go):
  if any(lo<=i<hi for lo,hi in spans):continue
  target=[]
  for j in dests:
   for lo,hi in spans:
    if lo<=j<hi:assert j==lo,('outside entry into negation macro',i,j,lo,hi)
   target.append(mapped(j))
  assert gn[mapped(i)]==[op,target],i
  unchanged+=1
 assert gn==e.s.graph_arithmetic(rn)[0]
 # Expand the new macro sites back to their old F;I primitive program and check complete source CFG identity.
 back=e.sp.apply_closed_splices(new,{(mapped(lo),mapped(lo)+18):oldn for lo,hi in spans})
 assert e.flat(back)==e.flat(tree)
 assert e.s.graph_intervals(e.s.sites(back))==go
 data=e.s.compact(rn);name=Path(basename).stem+'-direct-negation18.json';(HERE/name).write_bytes(data)
 rec={'base':basename,'base_sha256':hashlib.sha256(raw).hexdigest(),'file':name,'sha256':hashlib.sha256(data).hexdigest(),'metrics':e.s.metrics(new),'negation_occurrences':len(spans),'old_spans':spans,'unchanged_instructions_bound':unchanged,'macro_bound_samples':count};records.append(rec);print(json.dumps(rec),flush=True)
(HERE/'result18.json').write_text(json.dumps({'records':records,'macro_formula':'T := 4*pair(T,1); W unchanged; X/Y cleared; other registers untouched','macro_nodes':['node46','CI7','CI7','node63'],'unbounded_obligation':'Compose pinned move1to6, pair6/1to7 and scale7to1 arithmetic contracts; bounded checks are not a replacement.','scope':'Same emitted formula word after macro expansion; exact external CFG preservation; no literal allocation/runtime claim.'},indent=2)+'\n')
