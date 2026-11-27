"""Pinned definition-only C1 Gamma7 setup; no artifact generation."""
from pathlib import Path
from functools import lru_cache
import hashlib,json
HERE=Path(__file__).resolve().parent
seed=HERE/'build_native_actual_c1_compose_output.py';assert hashlib.sha256(seed.read_bytes()).hexdigest()=='047567bd1289c4c2d2da0c25e7ee03a1423386fdaa9c6005ef7631af3da18f1a'
g={'__file__':str(seed)};exec(compile(seed.read_text().split('\ntry:\n')[0],str(seed),'exec'),g)
AP='39b2264ae1ec5c42bb94046fc34131b0e13379e047595ed27c57508259271ebd';aligned=g['load'](HERE/'native-c1-whole-p-both-outer-certificate.json',AP);source=g['source'];witness=g['witness']
def clauses(c,j):
 out=[]
 for _ in range(10):a,j=g['split_and'](c,j);out.append(a)
 return out+[j]
assert clauses(aligned,9149)[7]==9011 and clauses(source,7073)[7]==6664
old=g['parse'](aligned,9011);new=g['parse'](source,6664);assert g['fv'](old)==g['fv'](new)=={1,29}
assert old==g['subst'](g['parse'](witness,clauses(witness,7385)[7]),17,29)
F=('F',)
def arr(a):assert a[0]=='I';return a[1:]
def both(a):
 m,f=arr(a);assert f==F;a,nb=arr(m);b,f=arr(nb);assert f==F;return a,b
def allD(a,x):assert a[:2]==('Q',x);return arr(a[2])
def exD(a,x):
 q,f=arr(a);assert f==F and q[:2]==('Q',x);b,f=arr(q[2]);assert f==F;return both(b)
def fields(a,labels):
 ar,asu,tr,tsu,x,y=labels;da,a=allD(a,ar);dsa,a=allD(a,asu);wa,a=arr(a);dt,a=exD(a,tr);dst,a=exD(a,tsu);wt,fil=both(a);dx,a=allD(fil,x);dy,mat=allD(a,y);fw,bw=both(mat);at,rhs=arr(fw);assert arr(bw)==(rhs,at);rr,ra=both(rhs)
 return {'domains':[da,dsa,dt,dst,dx,dy],'WellA':wa,'WellT':wt,'Filter':fil,'Matrix':mat,'AppT':at,'AppR':rr,'AppA':ra}
oldfields=fields(old,(20,12,27,28,6,7));newfields=fields(new,(31,32,33,34,35,36))
changes={};mapping={20:31,12:32,27:33,28:34}
@lru_cache(None)
def move(a):
 if a[0]in('F','R'):return a
 if a[0]=='I':return ('I',move(a[1]),move(a[2]))
 assert a[0]=='Q';x,b=a[1:];y=mapping.get(x,x)
 if x!=y:
  assert y not in g['fv'](b)-{x};changes[x]=changes.get(x,0)+1;b=g['subst'](b,x,y)
 return ('Q',y,move(b))
middle=move(old);assert changes=={20:1,12:1,27:1,28:1};mf=fields(middle,(31,32,33,34,6,7))
def oldD(x):return ('Q',2,('I',('R',1,2),('R',x,2)))
filterpartial=('Q',35,('I',oldD(35),('Q',36,('I',oldD(36),newfields['Matrix']))))
assert g['fv'](mf['Filter'])==g['fv'](filterpartial)=={1,29,31,33}
# Exact second-coordinate diagonal, not the first-coordinate clause.
assert oldfields['AppA']==g['subst'](oldfields['AppA'],6,7)
assert 6 not in g['fv'](oldfields['AppA']) and 7 in g['fv'](oldfields['AppA'])
assert 35 not in g['fv'](newfields['AppA']) and 36 in g['fv'](newfields['AppA'])
middle_outer=middle
fil=mf['Filter'];assert fil[:2]==('Q',6);fb=g['subst'](fil[2],6,35);assert fb[0]=='I'and fb[2][:2]==('Q',7)
newfil=('Q',35,('I',fb[1],('Q',36,g['subst'](fb[2][2],7,36))))
@lru_cache(None)
def replacefil(a):
 if a==fil:return newfil
 if a[0]in('F','R'):return a
 if a[0]=='I':return ('I',replacefil(a[1]),replacefil(a[2]))
 return ('Q',a[1],replacefil(a[2]))
middle=replacefil(middle_outer);mf=fields(middle,(31,32,33,34,35,36));assert g['fv'](middle)=={1,29}

