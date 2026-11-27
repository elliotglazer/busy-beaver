"""Definition-only C1 Gamma2 intake; exact whole-source context and binding map."""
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
assert clauses(aligned,9149)[2]==8831 and clauses(source,7073)[2]==6431
old=g['parse'](aligned,8831);new=g['parse'](source,6431);assert g['fv'](old)==g['fv'](new)=={1,29};original=clauses(witness,7385)[2];assert old==g['subst'](g['parse'](witness,original),17,29)
F=('F',)
def arr(a):assert a[0]=='I';return a[1:]
def both(a):
 m,f=arr(a);assert f==F;a,nb=arr(m);b,f=arr(nb);assert f==F;return a,b
def allD(a,x):assert a[:2]==('Q',x);return arr(a[2])
def exD(a,x):
 q,f=arr(a);assert f==F and q[:2]==('Q',x);b,f=arr(q[2]);assert f==F;return both(b)
def fields(a,vs):
 ar,asu,br,bsu,tr,tsu,x,y=vs;da,a=allD(a,ar);dsa,a=allD(a,asu);wa,a=arr(a);db,a=allD(a,br);dsb,a=allD(a,bsu);wb,a=arr(a);dt,a=exD(a,tr);dst,a=exD(a,tsu);wt,fil=both(a);dx,a=allD(fil,x);dy,mat=allD(a,y);fw,bw=both(mat);at,rhs=arr(fw);assert arr(bw)==(rhs,at);rr,union=both(rhs);na,rb=arr(union);ra,f=arr(na);assert f==F
 return {'domains':[da,dsa,db,dsb,dt,dst,dx,dy],'WellA':wa,'WellB':wb,'WellT':wt,'Filter':fil,'Matrix':mat,'AppT':at,'AppR':rr,'AppA':ra,'AppB':rb}
oldfields=fields(old,(20,12,22,31,27,28,6,7));newfields=fields(new,(31,32,33,34,35,36,37,38))
# This is only the precise target syntax. Actual native Alpha pays any capture.
mapping={20:31,12:32,22:33,31:34,27:35,28:36};changes={}
@lru_cache(None)
def move(a,env=()):
 env=dict(env)
 if a[0]=='F':return a
 if a[0]=='R':return ('R',env.get(a[1],a[1]),env.get(a[2],a[2]))
 if a[0]=='I':return ('I',move(a[1],tuple(sorted(env.items()))),move(a[2],tuple(sorted(env.items()))))
 assert a[0]=='Q';x,b=a[1:];y=mapping.get(x,x)
 if x!=y:changes[x]=changes.get(x,0)+1
 env[x]=y;return ('Q',y,move(b,tuple(sorted(env.items()))))
middle=move(old);assert changes=={20:1,12:1,22:1,31:1,27:1,28:1};mf=fields(middle,(31,32,33,34,35,36,6,7));assert g['fv'](middle)=={1,29}
# Actual first Alpha20->31 must freshen the nested old support31.
assert 31 in g['labs'](old[2]) and 31 not in g['fv'](old[2])-{20}
def oldD(x):return ('Q',2,('I',('R',1,2),('R',x,2)))
filterpartial=('Q',37,('I',oldD(37),('Q',38,('I',oldD(38),newfields['Matrix']))))
assert g['fv'](mf['Filter'])==g['fv'](filterpartial)=={1,29,31,33,35}
