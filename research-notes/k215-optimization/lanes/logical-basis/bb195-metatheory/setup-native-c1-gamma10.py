"""Exact C1 Gamma10 source and two bounded alpha targets; no artifact generation."""
from pathlib import Path
from functools import lru_cache
import hashlib,json
HERE=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes\k-schema\viable-alternative')
seed=HERE/'build_native_actual_c1_compose_output.py';assert hashlib.sha256(seed.read_bytes()).hexdigest()=='047567bd1289c4c2d2da0c25e7ee03a1423386fdaa9c6005ef7631af3da18f1a';g={'__file__':str(seed)};exec(compile(seed.read_text().split('\ntry:\n')[0],str(seed),'exec'),g)
AP='39b2264ae1ec5c42bb94046fc34131b0e13379e047595ed27c57508259271ebd';aligned=g['load'](HERE/'native-c1-whole-p-both-outer-certificate.json',AP);source=g['source'];witness=g['witness']
def clauses(c,j):
 out=[]
 for _ in range(10):a,j=g['split_and'](c,j);out.append(a)
 return out+[j]
assert clauses(aligned,9149)[10]==9119 and clauses(source,7073)[10]==7043
old=g['parse'](aligned,9119);new=g['parse'](source,7043);assert g['fv'](old)==g['fv'](new)=={1,29};original=clauses(witness,7385)[10];assert old==g['subst'](g['parse'](witness,original),17,29)
F=('F',)
def arr(a):assert a[0]=='I';return a[1:]
def both(a):
 m,f=arr(a);assert f==F;a,nb=arr(m);b,f=arr(nb);assert f==F;return a,b
def allD(a,x):assert a[:2]==('Q',x);return arr(a[2])
def exD(a,x):
 q,f=arr(a);assert f==F and q[:2]==('Q',x);b,f=arr(q[2]);assert f==F;return both(b)
def fields(a,vs):
 ar,asu,br,bsu,tr,tsu,x,y,z=vs;da,a=allD(a,ar);dsa,a=allD(a,asu);wa,a=arr(a);db,a=allD(a,br);dsb,a=allD(a,bsu);wb,a=arr(a);dt,a=exD(a,tr);dst,a=exD(a,tsu);wt,fil=both(a);dx,a=allD(fil,x);dy,mat=allD(a,y);fw,bw=both(mat);at,rhs=arr(fw);assert arr(bw)==(rhs,at);rr,rest=both(rhs);nb,inner=both(rest);dz,pair=exD(inner,z);edgeA,edgeB=both(pair)
 return {'domains':[da,dsa,db,dsb,dt,dst,dx,dy,dz],'WellA':wa,'WellB':wb,'WellT':wt,'Filter':fil,'Matrix':mat,'AppT':at,'AppR':rr,'Nb':nb,'Inner':inner,'EdgeA':edgeA,'EdgeB':edgeB}
oldfields=fields(old,(24,32,26,3,27,28,6,7,30));newfields=fields(new,(31,32,33,34,35,36,37,38,39))
assert oldfields['Nb']==g['nb'](100,6,7)and newfields['Nb']==g['nb'](4096,37,38)
assert g['fv'](oldfields['EdgeB'])=={1,26,6,30}and g['fv'](newfields['EdgeB'])=={1,33,37,39}
assert g['fv'](oldfields['EdgeA'])=={1,24,6,30}and g['fv'](newfields['EdgeA'])=={1,31,37,39}
def rename_binders(a,mapping):
 changes={}
 @lru_cache(None)
 def go(a,env=()):
  env=dict(env)
  if a[0]=='F':return a
  if a[0]=='R':return ('R',env.get(a[1],a[1]),env.get(a[2],a[2]))
  if a[0]=='I':return ('I',go(a[1],tuple(sorted(env.items()))),go(a[2],tuple(sorted(env.items()))))
  assert a[0]=='Q';x,b=a[1:];y=mapping.get(x,x)
  if x!=y:changes[x]=changes.get(x,0)+1
  env[x]=y;return ('Q',y,go(b,tuple(sorted(env.items()))))
 return go(a),changes
middle,changes=rename_binders(old,{24:31,26:33,3:34,27:35,28:36});assert changes=={24:1,26:1,3:1,27:1,28:1};mf=fields(middle,(31,32,33,34,35,36,6,7,30));assert g['fv'](middle)=={1,29}
filterpartial,member_changes=rename_binders(mf['Filter'],{6:37,7:38,30:39});assert member_changes=={6:1,7:1,30:1}
@lru_cache(None)
def replacefil(a):
 if a==mf['Filter']:return filterpartial
 if a[0]in('F','R'):return a
 if a[0]=='I':return ('I',replacefil(a[1]),replacefil(a[2]))
 return ('Q',a[1],replacefil(a[2]))
membermiddle=replacefil(middle);mmf=fields(membermiddle,(31,32,33,34,35,36,37,38,39));assert mmf['Filter']==filterpartial
assert g['fv'](filterpartial)==g['fv'](mf['Filter'])=={1,29,31,33,35}

assert oldfields['EdgeA']!=oldfields['EdgeB']
