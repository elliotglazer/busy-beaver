"""Exact old inverse C3 P -> cycle-P antecedent source intake; not a proof."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];QDIR=W/'lanes/q-machine/viable-alternative';START=time.monotonic()
WP='cbfbe4a088cc0a1b9f44805953fd80bfd9ab24bf8321e9ebe2c645d6b5682e44';CP='c7c6d53bded9484ab0ae9fbe4643bf8812906551eaba60790662ddb55d467953'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
w=load(H/'native-c3-whole-witness-coordinate-certificate.json',WP);c=load(QDIR/'native-c3-cycle-p-outer-certificate.json',CP)
def ops(cert):
 ts=cert['terms'];f=ts.index(['NUM',1])
 def im(j):assert ts[j][0]=='I';return ts[j][1:]
 def both(j):n,z=im(j);assert z==f;a,b=im(n);b,z=im(b);assert z==f;return a,b
 def ex(j,v):q,z=im(j);assert z==f and ts[q][0]=='Q'and ts[ts[q][1]]==['NUM',v];a,z=im(ts[q][2]);assert z==f;return a
 def allD(j,v):assert ts[j][0]=='Q'and ts[ts[j][1]]==['NUM',v];return im(ts[j][2])
 return im,both,ex,allD
wi,wb,we,wa=ops(w);ci,cb,ce,ca=ops(c)
s=next(s for s in w['templates']if s['name']=='c3_emptySourceHasTypedUInverseWitnessFixed');_,j=wi(s['output']);_,j=wb(we(j,23));typed,graphs=wb(we(j,24));_,j=wb(typed);_,j=wb(j);oldP,_=wb(j);assert oldP==7415
cycleP=c['definitions']['OriginalP7415'];assert c['terms'][c['templates'][-1]['output']]==['I',cycleP,c['definitions']['OuterAlignedOldP24_25']]
def parse(cert,j):
 ts=cert['terms']
 @lru_cache(None)
 def go(i):
  t=ts[i]
  if t[0]=='NUM':assert t[1]==1;return ('F',)
  if t[0]=='I':return ('I',go(t[1]),go(t[2]))
  if t[0]=='R':assert all(ts[k][0]=='NUM'and type(ts[k][1])is int and ts[k][1]>0 for k in t[1:]);return ('R',ts[t[1]][1],ts[t[2]][1])
  assert t[0]=='Q'and ts[t[1]][0]=='NUM'and ts[t[1]][1]>0;return ('Q',ts[t[1]][1],go(t[2]))
 return go(j)
@lru_cache(None)
def fv(a):
 if a[0]=='F':return frozenset()
 if a[0]=='R':return frozenset(a[1:])
 if a[0]=='I':return fv(a[1])|fv(a[2])
 assert a[0]=='Q';return fv(a[2])-{a[1]}
@lru_cache(None)
def labs(a):
 if a[0]=='F':return frozenset()
 if a[0]=='R':return frozenset(a[1:])
 if a[0]=='I':return labs(a[1])|labs(a[2])
 assert a[0]=='Q';return labs(a[2])|{a[1]}
captures=[]
@lru_cache(None)
def sub(a,x,y):
 if x==y or x not in fv(a):return a
 if a[0]=='R':return ('R',*(y if z==x else z for z in a[1:]))
 if a[0]=='I':return ('I',sub(a[1],x,y),sub(a[2],x,y))
 assert a[0]=='Q';z,b=a[1:]
 if z==x:return a
 if z==y:
  f=1+max(labs(b)|{x,y});captures.append([z,f]);b=sub(b,z,f);z=f
 return ('Q',z,sub(b,x,y))
Original=parse(w,oldP);Target=parse(c,cycleP);assert fv(Original)==fv(Target)=={1,23}
assert Original[0:2]==('Q',17)and Original[2][0]=='I'
domain=Original[2][1];q19=Original[2][2];assert q19[:2]==('Q',19)
q20=('Q',20,sub(q19[2],19,20));First=('Q',17,('I',domain,q20));assert fv(First)=={1,23};support_captures=list(captures)
def fields(a):
 assert a[:2]==('Q',17)and a[2][0]=='I';dr,inner=a[2][1:];assert inner[:2]==('Q',20)and inner[2][0]=='I';ds,b=inner[2][1:];assert b[0]=='I';well,b=b[1:];assert b[0]=='I';subset,p0=b[1:];return {'Drow':dr,'Dsupport':ds,'Well':well,'Subset':subset,'P0':p0}
f=fields(First);t=fields(Target)
def both_ast(a):assert a[0]=='I'and a[2]==('F',)and a[1][0]=='I'and a[1][2][0]=='I'and a[1][2][2]==('F',);return a[1][1],a[1][2][1]
def split(a):
 out=[]
 for _ in range(10):v,a=both_ast(a);out.append(v)
 return out+[a]
dpool={}
def put(a):
 if a not in dpool:assert len(dpool)<50000;dpool[a]=len(dpool)
 return dpool[a]
@lru_cache(None)
def db(a,scope=()):
 if a[0]=='F':return put(('F',))
 if a[0]=='I':return put(('I',db(a[1],scope),db(a[2],scope)))
 if a[0]=='Q':return put(('Q',db(a[2],(a[1],)+scope)))
 assert a[0]=='R';return put(('R',*(('B',scope.index(z))if z in scope else('V',z)for z in a[1:])))
assert db(Original)==db(Target)==db(First)
clauses_old=split(f['P0']);clauses_target=split(t['P0']);comparisons=[]
for k,(a,b)in enumerate(zip(clauses_old,clauses_target)):
 counts=Counter();renames=Counter();blocked=[]
 @lru_cache(None)
 def cmp(a,b):
  assert time.monotonic()-START<25
  if a==b:counts['identity']+=1;return
  assert a[0]==b[0]
  if a[0]=='I':counts['implication']+=1;cmp(a[1],b[1]);cmp(a[2],b[2]);return
  if a[0]=='Q':
   x,u=a[1:];y,v=b[1:]
   if x==y:counts['same_binder']+=1;cmp(u,v);return
   counts['alpha']+=1;renames[x,y]+=1
   if y in fv(u)-{x}:blocked.append([x,y]);return
   cmp(sub(u,x,y),v);return
  raise AssertionError(('different free atom',k,a,b))
 cmp(a,b);assert db(a)==db(b)
 comparisons.append({'index':k,'literal':a==b,'binding_equivalent':True,'free_labels':sorted(fv(a)),'counts':dict(counts),'binder_pairs':[[x,y,n]for(x,y),n in sorted(renames.items())],'blocked_free_target':blocked})
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'SOURCE_ONLY_C3_OLD_P_ALIGNMENT_INTAKE','source_witness_sha256':WP,'cycle_outer_sha256':CP,'source_P_term':oldP,'target_P_term':cycleP,'required_full_direction':'actual old C3 P -> cycle OriginalP7415','free_labels':[1,23],'first_paid_component':{'outer_row_label':17,'support_alpha':[19,20],'captures':support_captures,'full_result_binding_equivalent':True,'full_result_equals_target':First==Target},'field_literal_after_support_alpha':{k:f[k]==t[k]for k in f},'P0_clauses':comparisons,'source_shared_binding_nodes':len(dpool),'seconds':time.monotonic()-START,'scope':'Source intake only. Binding equality is not a native proof. Native19->20 component and remaining P0 field proofs still required.'}
assert time.monotonic()-START<25
p=H/'c3-old-p-alignment-intake-v2.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
