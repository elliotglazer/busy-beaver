from pathlib import Path
import sys,json,hashlib
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE.parent/'pa196-backend'),str(HERE.parent/'conditional-pointed')]
import baseline as e
from compile_k import safe
from price import mapped_binding
I,R,Q,N,E=e.I,e.R,e.Q,e.Nn,e.E
C=I(R('a','b'),I(E('a','c'),R('c','b')))
D=I(E('a','b'),Q('c',E('a','b')));V=I(R('a','b'),Q('c',R('a','b')))
def bform(order):
 f=safe('a','b','c')
 for k in reversed(order):f=I({'C':C,'D':D,'V':V}[k],f)
 return N(f)
def binding(old,new,edits):
 def at(i):return i+sum(n-hi+lo for lo,hi,n in edits if hi<=i)
 count=0
 for i,(ef,ds)in enumerate(old):
  if any(lo<=i<hi for lo,hi,n in edits):continue
  dest=[]
  for j in ds:
   for lo,hi,n in edits:
    if lo<=j<hi:assert j==lo,(i,j,lo,hi)
   dest.append(at(j))
  assert new[at(i)]==[ef,dest],(i,new[at(i)],[ef,dest]);count+=1
 return count
reports=[]
for base in ['pa-round2-0-0-h5swap.json','pa-round2-1-0-h5swap.json']:
 raw=(HERE.parent/'pa196-backend'/base).read_bytes();tree=e.s.tree(json.loads(raw));g=e.s.graph_intervals(e.s.sites(tree))
 cf=e.sp.serial(e.sp.closed_forest(tree,1085,1381));assert len(e.flat(cf))==296
 for name,insert,last in [('CDV',2258,4135),('DCV',2504,4108),('DVC',2746,4079)]:
  firsthi=insert+26;lasthi=last+(29 if last==4079 else 27)
  first=e.sp.serial(e.sp.closed_forest(tree,insert,firsthi));tail=e.sp.serial(e.sp.closed_forest(tree,last,lasthi))
  edits={(1085,1381):None,(insert,firsthi):(cf,first),(last,lasthi):(tail,e.mac['I'])}
  t=e.sp.apply_closed_splices(tree,edits);sites=e.s.sites(t);gn=e.s.graph_intervals(sites)
  count=binding(g,gn,[(lo,hi,0 if v is None else len(e.flat(v)))for(lo,hi),v in edits.items()])
  forest,_=e.parse(t,1962,4236);assert len(forest)==1 and forest[0][0]==bform(name),(name,forest)
  assert gn==e.s.graph_arithmetic(sites)[0]
  data=e.s.compact(sites);filename=Path(base).stem+'-surgical-'+name+'.json';(HERE/filename).write_bytes(data)
  r={'base':base,'variant':name,'file':filename,'sha256':hashlib.sha256(data).hexdigest(),'metrics':e.s.metrics(t),'unchanged_instructions_bound':count,'retained_K_core_word':True,'scope':'Exact source AST and external CFG. Guarded C is antecedent-exchanged head3.'};reports.append(r);print(json.dumps(r),flush=True)
(HERE/'surgical-result.json').write_text(json.dumps(reports,indent=2)+'\n')

