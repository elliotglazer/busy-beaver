"""Exact C1 P0 intake. Definition comparison, not a native inference."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import json,hashlib,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';START=time.monotonic()
PINS={'c1_witness':'4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86','c2_witness':'ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad','aligned_c1':'39b2264ae1ec5c42bb94046fc34131b0e13379e047595ed27c57508259271ebd','source':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','c2_p0':'55f68595bc10c81511b7ccda05be3ac6da13b42e0946d949920a40a8a3c7d59b'}
files={'c1_witness':H/'native-c1-whole-witness-coordinate-certificate.json','c2_witness':H/'native-c2-whole-witness-coordinate-certificate.json','aligned_c1':H/'native-c1-whole-p-both-outer-certificate.json','source':H/'x0-full-definition-block-v1.json','c2_p0':E/'native-c2-shallow-p0-linked-certificate.json'}
C={}
for k,p in files.items():
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==PINS[k];C[k]=json.loads(raw)
T=[];ix={}
def t(k,*a):
 z=(k,*a)
 if z not in ix:assert len(T)<50000;ix[z]=len(T);T.append(z)
 return ix[z]
def importer(c):
 @lru_cache(None)
 def imp(j):
  z=c['terms'][j]
  if z[0]=='NUM':return t(*z)
  assert z[0]in('I','R','Q');return t(z[0],imp(z[1]),imp(z[2]))
 return imp
im={k:importer(c)for k,c in C.items()};F=t('NUM',1)
def arrow(j):assert T[j][0]=='I';return T[j][1:]
def both(j):
 m,f=arrow(j);assert f==F;a,nb=arrow(m);b,f=arrow(nb);assert f==F;return a,b
def ad(j,z):
 q=T[j];assert q[:2]==('Q',t('NUM',z));return arrow(q[2])
def ex(j,z):
 q,f=arrow(j);assert f==F and T[q][:2]==('Q',t('NUM',z));b,f=arrow(T[q][2]);assert f==F;return b
def pfields(j,labels):
 ds=[]
 for z in labels:d,j=ad(j,z);ds.append(d)
 w,j=arrow(j);s,p=arrow(j);return {'D':ds,'Well':w,'Subset':s,'P0':p}
def split(j):
 out=[]
 for _ in range(10):a,j=both(j);out.append(a)
 return out+[j]
# Recover C1 P from the actual original single Ex27/Ex28 witness.
r=C['c1_witness']['templates'][-1];_,j=arrow(im['c1_witness'](r['output']));_,j=both(ex(j,27));bundle,_=both(ex(j,28));_,j=both(bundle);_,j=both(j);oldP,_=both(j)
assert oldP==im['c1_witness'](7415)
# Recover canonical P from the exact C1 clause and same graph/support positions.
j=im['source'](C['source']['roots']['X0Composition_X17'])
for row,support,n in((19,20,4),(21,22,4),(23,24,3),(25,26,3)):
 for z in(row,support):_,j=ad(j,z)
 for _ in range(n):_,j=arrow(j)
_,j=arrow(j);_,j=both(ex(j,27));_,j=both(ex(j,28));_,j=both(j);canonP,_=both(j);assert canonP==im['source'](7079)
sc=C['aligned_c1']['templates'][-1];src,alignedP=arrow(im['aligned_c1'](sc['output']));assert src==oldP
of=pfields(alignedP,(29,30));nf=pfields(canonP,(29,30));assert of['P0']==im['aligned_c1'](9149)and nf['P0']==im['source'](7073)
@lru_cache(None)
def fv(j):
 z=T[j]
 if z[0]=='NUM':assert z[1]==1;return frozenset()
 if z[0]=='R':return frozenset(T[k][1]for k in z[1:])
 if z[0]=='I':return fv(z[1])|fv(z[2])
 return fv(z[2])-{T[z[1]][1]}
@lru_cache(None)
def labs(j):
 z=T[j]
 if z[0]=='NUM':return frozenset()
 if z[0]=='R':return frozenset(T[k][1]for k in z[1:])
 if z[0]=='I':return labs(z[1])|labs(z[2])
 return labs(z[2])|{T[z[1]][1]}
def substitute(root,x,y):
 events=[]
 @lru_cache(None)
 def sub(j,a,b):
  z=T[j]
  if a==b or a not in fv(j):return j
  if z[0]=='R':return t('R',*(t('NUM',b if T[k][1]==a else T[k][1])for k in z[1:]))
  if z[0]=='I':return t('I',sub(z[1],a,b),sub(z[2],a,b))
  v=T[z[1]][1];body=z[2]
  if v==a:return j
  if v==b:
   w=max(labs(body)|{a,b})+1;events.append({'old':v,'new':w,'substitute':[a,b]});return t('Q',t('NUM',w),sub(sub(body,v,w),a,b))
  return t('Q',z[1],sub(body,a,b))
 return sub(root,x,y),events
common,captures=substitute(im['c1_witness'](7385),17,29);assert common==of['P0'] and fv(common)==fv(nf['P0'])=={1,29}
common2,_=substitute(im['c2_witness'](7385),17,24);p2=C['c2_p0'];assert common2==im['c2_p0'](p2['definitions']['OldCaptureSafeP0']) and im['source'](11484)==im['c2_p0'](p2['definitions']['ActualP0'])
olds,news,old2,new2=map(split,(common,nf['P0'],common2,im['source'](11484)))
perm={3:22,12:20,14:31,20:21,21:12,22:27,23:28,25:32,27:3,28:14,31:23,32:25}
def map_labels(root,f):
 @lru_cache(None)
 def go(j):
  z=T[j]
  if z[0]=='NUM':return t('NUM',f(z[1]))
  return t(z[0],go(z[1]),go(z[2]))
 return go(root)
assert map_labels(im['c2_witness'](7385),lambda n:perm.get(n,n))==im['c1_witness'](7385)
# Canonical de Bruijn DAG comparison is a definition diagnostic only.
DB=[];di={}
def dnode(k,*a):
 z=(k,*a)
 if z not in di:di[z]=len(DB);DB.append(z)
 return di[z]
@lru_cache(None)
def db(j,env=()):
 z=T[j]
 if z[0]=='NUM':return dnode('F')
 if z[0]=='R':return dnode('R',*(dnode('B',env[::-1].index(T[k][1]))if T[k][1]in env else dnode('V',T[k][1])for k in z[1:]))
 if z[0]=='I':return dnode('I',db(z[1],env),db(z[2],env))
 return dnode('Q',db(z[2],env+(T[z[1]][1],)))
def id_in(c,root):
 lookup={im[c](j):j for j in range(len(C[c]['terms']))if C[c]['terms'][j][0]!='VAR'}
 return lookup.get(root)
def dag_size(root):
 todo=[root];seen=set()
 while todo:
  j=todo.pop()
  if j in seen:continue
  seen.add(j);z=T[j]
  if z[0]in('I','R','Q'):todo.extend(z[1:])
 return len(seen)
# Index only the exact clause subtrees, excluding proof-library terms.
def rawsplit(c,j):
 ts=c['terms'];out=[]
 for _ in range(10):
  n=ts[j];assert n[0]=='I'and ts[n[2]]==['NUM',1];n=ts[n[1]];assert n[0]=='I';out.append(n[1]);n=ts[n[2]];assert n[0]=='I'and ts[n[2]]==['NUM',1];j=n[1]
 return out+[j]
rev={'aligned_c1':{im['aligned_c1'](j):j for j in rawsplit(C['aligned_c1'],9149)},'source':{im['source'](j):j for root in(7073,11484)for j in rawsplit(C['source'],root)}}
meaning=['App(A,x,y)','not App(A,x,y)','App(A,x,y) or App(B,x,y)','App(A,x,y) and App(B,x,y)','Nb(x,y)','not(Nb(x,u) and Nb(y,v))','App(A,x,x)','App(A,y,y)','Nb(x,y) and Ex z(App(A,z,z) and App(B,z,y))','Nb(x,y) and Ex z(App(A,z,z) and App(B,x,z))','Nb(x,y) and Ex z(App(F,x,z) and App(G,x,z))']
clauses=[]
for n,(a,b,a2,b2)in enumerate(zip(olds,news,old2,new2)):
 assert fv(a)==fv(b)=={1,29} and fv(a2)==fv(b2)=={1,24}
 shiftednew=map_labels(b2,lambda v:v+5 if 22<=v<4096 else v);assert shiftednew==b
 mapped=map_labels(a2,lambda v:perm.get(v,v));candidate,events=substitute(mapped,24,29)
 assert db(candidate)==db(a)
 # No single raw +5 map works on both named endpoints.
 rawshiftold=map_labels(a2,lambda v:v+5 if 22<=v<4096 else v)
 captures1=substitute(split(im['c1_witness'](7385))[n],17,29)[1]
 clauses.append({'index':n,'gamma':meaning[n],'c1_aligned_old_term':rev['aligned_c1'].get(a),'c1_canonical_term':rev['source'][b],'c2_common_old_local_term':p2['definitions']['old_clauses'][n],'c2_canonical_term':rev['source'][b2],'c1_old_unique_nodes':dag_size(a),'c1_canonical_unique_nodes':dag_size(b),'c1_capture_events':captures1,'canonical_C2_shift_plus5_literal':True,'old_C2_plus5_literal_matches':rawshiftold==a,'old_C2_finite_perm_then_free24to29_literal':candidate==a,'old_C2_finite_perm_then_free24to29_binding_equal':True,'comparison_capture_events':events,'direct_closed_C2_proof_reusable':False,'native_recipe':'Direct fixed R-only Alpha/probe/implication/quantifier alignment, bounded candidate'if n==4 else'Concrete clause: independently rebuild every native row at this layout or pay parameter/output/member alpha plus exact App/Well/domain/probe maps; no whole-clause parameter schema exists.'})
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'EXACT_C1_COMMON_P0_SOURCE_INTAKE_NOT_PROOF','source_pins':PINS,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_ids':{'actual_old_P':7415,'paid_aligned_P0':9149,'canonical_P':7079,'canonical_P0':7073},'whole_capture_events':captures,'clauses':clauses,'parametric_native_suppliers':['Guarded domain(row,probe) both directions','Guarded App(row) at fixed member/binder layouts only','Neighborhood probe change under endpoint guards','Closed propositional and quantifier composition templates'],'nonparametric_suppliers':['Every concrete C2 Gamma clause','The C2 shallow P0 conjunction','The C2 full-P implication'],'next_bounded_child':{'index':4,'direction':'C1 aligned old clause to exact canonical C1 clause','status':'not yet constructed in this receipt'},'seconds':time.monotonic()-START,'scope':'Definition and binding comparisons only. No numeric-label permutation, de Bruijn cast, or substitution rule is added to native proofs. Ten conjunction maps and whole-P quantifier assembly still require actual eleven child proofs.'}
out=H/'c1-common-p0-intake.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
