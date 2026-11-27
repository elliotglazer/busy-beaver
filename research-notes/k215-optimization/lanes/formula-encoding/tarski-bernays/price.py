from pathlib import Path
import sys,json,itertools,hashlib,time
HERE=Path(__file__).resolve().parent;PA=HERE.parent/'pa196-backend'
sys.path.insert(0,str(PA))
import baseline as e
from pa_word_dp import optimize
I=e.I
start=time.monotonic();src=PA/'pa-round2-0-0-h5swap.json';raw=src.read_bytes();tree=e.s.tree(json.loads(raw));old=e.s.graph_intervals(e.s.sites(tree))
assert e.flat(tree)[238:264]==e.flat(e.mac['b'])
t0=e.sp.apply_closed_splices(tree,{(238,264):e.mac['a']})
partial=I(I('a','u'),'a');peirce=I(partial,'a')
records=[]
for perm in itertools.permutations('abc'):
 a,b,c=perm;K=I(a,I(b,a));B=I(I(a,b),I(I(b,c),I(a,c)))
 for order in [0,1]:
  fs=[K,B]if order==0 else[B,K]
  tokens=('a','I')+sum((e.postfix(f)for f in fs),())
  length=sum(len(e.flat(e.mac[x]))for x in tokens)
  t=optimize(t0,291,503,tokens,width=3);rows=e.s.sites(t);g=e.s.graph_intervals(rows);delta=length-212
  got,_=e.parse(t,291,291+length,[(partial,291,291)])
  assert [x[0]for x in got]==[peirce]+fs
  def mp(i):return i+delta if 503<=i else i
  count=0
  for i,(op,ds)in enumerate(old):
   if 238<=i<264 or 291<=i<503:continue
   targets=[]
   for j in ds:
    if 238<=j<264:assert j==238
    if 291<=j<503:assert j==291
    targets.append(mp(j))
   assert g[mp(i)]==[op,targets],i
   count+=1
  assert g==e.s.graph_arithmetic(rows)[0]
  m=e.s.metrics(t);name='tb-'+''.join(perm)+'-'+str(order)+'.json';data=e.s.compact(rows)
  (HERE/name).write_bytes(data)
  rec={'permutation':''.join(perm),'order':order,'metrics':m,'file':name,'sha256':hashlib.sha256(data).hexdigest(),'tail_primitives':length,'unchanged_instructions_bound':count};records.append(rec);print(json.dumps(rec),flush=True)
(HERE/'result.json').write_text(json.dumps({'seconds':time.monotonic()-start,'base_sha256':hashlib.sha256(raw).hexdigest(),'records':records,'calculus':'Tarski-Bernays K,Syll,Peirce plus every original modal/K row; Peirce(A,U) uses original U<=B restriction but B is otherwise free, so every pair occurs. K/Syll triples occur with U=0.','scope':'Full source AST and CFG checks only. Physical allocation and runtime not attempted.'},indent=2)+'\n')
