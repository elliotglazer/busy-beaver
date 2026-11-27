"""Definition/source setup only for exact reverse U-input Gamma9."""
from pathlib import Path
from functools import lru_cache
import ast,copy,json,hashlib,time
OUT=Path(__file__).resolve().parent;W=OUT.parents[2];Q=W/'lanes/q-machine/viable-alternative'
seed=Q/'build_native_u_ps_gamma4_reverse.py';PIN='196057688cf34a478e646c1e8eec00665d31eda2c0d2ae9effcc4c831f0641af';assert hashlib.sha256(seed.read_bytes()).hexdigest()==PIN
g={'__file__':str(seed)};exec(compile(seed.read_text().split('\ntry:\n')[0],str(seed),'exec'),g)
O,S=g['old'],g['source'];np,op=g['np'],g['op'];oid,nid=op['Gamma'][9],np['Gamma'][9];assert(oid,nid)==(7244,12144)
old=g['subst'](g['parse'](O,oid),17,26);new=g['parse'](S,nid);assert g['fv'](old)==g['fv'](new)=={1,26}
full=g['subst'](g['parse'](O,7385),17,26);j=full
for _ in range(9):_,j=g['both_ast'](j)
assert g['both_ast'](j)[0]==old

def rawparts(c,j,labels):
 ts=c['terms'];ff=next(i for i,t in enumerate(ts)if t==['NUM',1])
 def imp(j):assert ts[j][0]=='I';return ts[j][1:]
 def both(j):a,f=imp(j);assert f==ff;a,nb=imp(a);b,f=imp(nb);assert f==ff;return a,b
 def allD(j,z):assert ts[j][0]=='Q'and ts[ts[j][1]]==['NUM',z];return imp(ts[j][2])
 def exD(j,z):q,f=imp(j);assert f==ff and ts[q][0]=='Q'and ts[ts[q][1]]==['NUM',z];b,f=imp(ts[q][2]);assert f==ff;return both(b)
 ar,asu,br,bsu,tr,tsu,x,y,z=labels
 da,j=allD(j,ar);dsa,j=allD(j,asu);wa,j=imp(j);db,j=allD(j,br);dsb,j=allD(j,bsu);wb,j=imp(j)
 dt,j=exD(j,tr);dst,j=exD(j,tsu);wt,fil=both(j);dx,j=allD(fil,x);dy,mat=allD(j,y)
 fw,bw=both(mat);at,meet=imp(fw);assert imp(bw)==[meet,at];r,tail=both(meet);nb,inner=both(tail);dz,apps=exD(inner,z);aa,ab=both(apps)
 return {'WellA':wa,'WellB':wb,'WellT':wt,'Filter':fil,'Matrix':mat,'AppT':at,'AppR':r,'Nb':nb,'Inner':inner,'InnerD':dz,'DiagA':aa,'EdgeB':ab,'domains':[da,dsa,db,dsb,dt,dst,dx,dy,dz]}
oldparts=rawparts(O,oid,(12,21,3,14,22,23,6,7,30));newparts=rawparts(S,nid,(28,29,30,31,32,33,34,35,36))

def parts(a,labels):
 ar,asu,br,bsu,tr,tsu,x,y,z=labels
 def imp(j):assert j[0]=='I';return j[1:]
 def allD(j,v):assert j[:2]==('Q',v);return imp(j[2])
 def exD(j,v):t,f=imp(j);assert f==('F',)and t[:2]==('Q',v);b,f=imp(t[2]);assert f==('F',);return g['both_ast'](b)
 da,j=allD(a,ar);dsa,j=allD(j,asu);wa,j=imp(j);db,j=allD(j,br);dsb,j=allD(j,bsu);wb,j=imp(j)
 dt,j=exD(j,tr);dst,j=exD(j,tsu);wt,fil=g['both_ast'](j);dx,j=allD(fil,x);dy,mat=allD(j,y)
 fw,bw=g['both_ast'](mat);at,meet=imp(fw);assert imp(bw)==(meet,at);r,tail=g['both_ast'](meet);nb,inner=g['both_ast'](tail);dz,apps=exD(inner,z);aa,ab=g['both_ast'](apps)
 return {'WellA':wa,'WellB':wb,'WellT':wt,'Filter':fil,'Matrix':mat,'AppT':at,'AppR':r,'Nb':nb,'Inner':inner,'InnerD':dz,'DiagA':aa,'EdgeB':ab,'domains':[da,dsa,db,dsb,dt,dst,dx,dy,dz]}
pa=parts(old,(12,21,3,14,22,23,6,7,30));pb=parts(new,(28,29,30,31,32,33,34,35,36))
assert g['fv'](pa['DiagA'])=={1,12,30}and g['fv'](pa['EdgeB'])=={1,3,6,30}
assert g['fv'](pb['DiagA'])=={1,28,36}and g['fv'](pb['EdgeB'])=={1,30,34,36}
# This is a definition of an intermediate formula; the separately generated
# outer native certificate must pay every alpha step, including capture repair.
ren={12:28,21:29,3:30,14:31,22:32,23:33};moves={}
@lru_cache(None)
def move(a):
 if a[0]in('F','R'):return a
 if a[0]=='I':return('I',move(a[1]),move(a[2]))
 assert a[0]=='Q';x,b=a[1:];y=ren.get(x,x)
 if y!=x:
  assert y not in g['fv'](b)-{x};moves[x]=moves.get(x,0)+1;b=g['subst'](b,x,y)
 return('Q',y,move(b))
middle=move(old);assert moves=={x:1 for x in ren}
pm=parts(middle,(28,29,30,31,32,33,6,7,101));oldfilter=pm['Filter'];assert g['fv'](oldfilter)=={1,26,28,30,32}
# Only filter-bound6/7 and its capture-repaired z101 are renamed. Internal
# member6/7 quantifiers of old Well, outside this filter, remain unchanged.
moves_filter={}
@lru_cache(None)
def move_filter(a):
 if a[0]in('F','R'):return a
 if a[0]=='I':return('I',move_filter(a[1]),move_filter(a[2]))
 assert a[0]=='Q';x,b=a[1:];y={6:34,7:35,101:36}.get(x,x)
 if y!=x:
  assert y not in g['fv'](b)-{x};moves_filter[x]=moves_filter.get(x,0)+1;b=g['subst'](b,x,y)
 return('Q',y,move_filter(b))
partial=move_filter(oldfilter);assert moves_filter=={6:1,7:1,101:1}and g['fv'](partial)==g['fv'](oldfilter)
@lru_cache(None)
def replace(a):
 if a==oldfilter:return partial
 if a[0]in('F','R'):return a
 if a[0]=='I':return('I',replace(a[1]),replace(a[2]))
 return('Q',a[1],replace(a[2]))
member_middle=replace(middle);pmm=parts(member_middle,(28,29,30,31,32,33,34,35,36));assert pmm['Filter']==partial
for key in('WellA','WellB','WellT'):assert pmm[key]==pm[key]

# Gamma9 keeps edge B(x,z), not Gamma8 B(z,y).
assert oldparts['EdgeB']==7195
assert pa['EdgeB']==g['subst'](g['subst'](g['parse'](O,6585),12,3),7,30)
