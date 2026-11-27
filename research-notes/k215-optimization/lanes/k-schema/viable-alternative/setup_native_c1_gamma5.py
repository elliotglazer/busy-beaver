"""Exact C1 Gamma5 source intake retaining the paid whole-P capture context."""
from pathlib import Path
from functools import lru_cache
import hashlib,json
HERE=Path(__file__).resolve().parent
seed=HERE/'build_native_actual_c1_compose_output.py';assert hashlib.sha256(seed.read_bytes()).hexdigest()=='047567bd1289c4c2d2da0c25e7ee03a1423386fdaa9c6005ef7631af3da18f1a';g={'__file__':str(seed)};exec(compile(seed.read_text().split('\ntry:\n')[0],str(seed),'exec'),g)
AP='39b2264ae1ec5c42bb94046fc34131b0e13379e047595ed27c57508259271ebd';aligned=g['load'](HERE/'native-c1-whole-p-both-outer-certificate.json',AP);source=g['source'];witness=g['witness']
def clauses(c,j):
 out=[]
 for _ in range(10):a,j=g['split_and'](c,j);out.append(a)
 return out+[j]
assert clauses(aligned,9149)[5]==8949 and clauses(source,7073)[5]==6532
old=g['parse'](aligned,8949);new=g['parse'](source,6532);assert g['fv'](old)==g['fv'](new)=={1,29};original=clauses(witness,7385)[5];raw=g['parse'](witness,original)
# Exact whole-P capture: old parameter29 becomes101 before free17 becomes29.
assert raw[:2]==('Q',14)and raw[2][2][:2]==('Q',29)
assert old==g['subst'](raw,17,29)and old[:2]==('Q',14)and old[2][2][:2]==('Q',101)
F=('F',)
def arr(a):assert a[0]=='I';return a[1:]
def both(a):
 m,f=arr(a);assert f==F;a,nb=arr(m);b,f=arr(nb);assert f==F;return a,b
def allD(a,x):assert a[:2]==('Q',x);return arr(a[2])
def exD(a,x):
 q,f=arr(a);assert f==F and q[:2]==('Q',x);b,f=arr(q[2]);assert f==F;return both(b)
def fields(a,vs):
 oa,ob,tr,tsu,x,y=vs;da,a=allD(a,oa);db,a=allD(a,ob);dt,a=exD(a,tr);dst,a=exD(a,tsu);wt,fil=both(a);dx,a=allD(fil,x);dy,mat=allD(a,y);fw,bw=both(mat);at,rhs=arr(fw);assert arr(bw)==(rhs,at);rr,negpair=both(rhs);pair,f=arr(negpair);assert f==F;na,nb=both(pair)
 return {'domains':[da,db,dt,dst,dx,dy],'WellT':wt,'Filter':fil,'Matrix':mat,'AppT':at,'AppR':rr,'NbA':na,'NbB':nb,'excluded':negpair}
oldfields=fields(old,(14,101,27,28,6,7));newfields=fields(new,(31,32,33,34,35,36))
assert oldfields['NbA']==g['nb'](100,6,14)and oldfields['NbB']==g['nb'](100,7,101)
assert newfields['NbA']==g['nb'](4096,35,31)and newfields['NbB']==g['nb'](4096,36,32)
mapping={14:31,101:32,27:33,28:34};changes={}
@lru_cache(None)
def move(a):
 if a[0]in('F','R'):return a
 if a[0]=='I':return ('I',move(a[1]),move(a[2]))
 assert a[0]=='Q';x,b=a[1:];y=mapping.get(x,x)
 if x!=y:assert y not in g['fv'](b)-{x};changes[x]=changes.get(x,0)+1;b=g['subst'](b,x,y)
 return ('Q',y,move(b))
middle=move(old);assert changes=={14:1,101:1,27:1,28:1};mf=fields(middle,(31,32,33,34,6,7));assert g['fv'](middle)=={1,29}
def oldD(x):return ('Q',2,('I',('R',1,2),('R',x,2)))
filterpartial=('Q',35,('I',oldD(35),('Q',36,('I',oldD(36),newfields['Matrix']))))
assert g['fv'](mf['Filter'])==g['fv'](filterpartial)=={1,29,31,32,33}
