"""Definition/source setup only for exact reverse U-input Gamma2."""
from pathlib import Path
from functools import lru_cache
import ast,copy,json,hashlib,time
OUT=Path(__file__).resolve().parent;W=OUT.parents[2];Q=W/'lanes/q-machine/viable-alternative'
seed=Q/'build_native_u_ps_gamma4_reverse.py';PIN='196057688cf34a478e646c1e8eec00665d31eda2c0d2ae9effcc4c831f0641af';assert hashlib.sha256(seed.read_bytes()).hexdigest()==PIN
g={'__file__':str(seed)};exec(compile(seed.read_text().split('\ntry:\n')[0],str(seed),'exec'),g)
O,S=g['old'],g['source'];np,op=g['np'],g['op'];oid,nid=op['Gamma'][2],np['Gamma'][2];assert(oid,nid)==(6716,11727)
old=g['subst'](g['parse'](O,oid),17,26);new=g['parse'](S,nid);assert g['fv'](old)==g['fv'](new)=={1,26}
full=g['subst'](g['parse'](O,7385),17,26);j=full
for _ in range(2):_,j=g['both_ast'](j)
assert g['both_ast'](j)[0]==old

def parts(a,labels):
 ar,asu,br,bsu,tr,tsu,x,y=labels
 def imp(j):assert j[0]=='I';return j[1:]
 def allD(j,z):assert j[:2]==('Q',z);return imp(j[2])
 def exD(j,z):q,f=imp(j);assert f==('F',)and q[:2]==('Q',z);b,f=imp(q[2]);assert f==('F',);return g['both_ast'](b)
 da,j=allD(a,ar);dsa,j=allD(j,asu);wa,j=imp(j);db,j=allD(j,br);dsb,j=allD(j,bsu);wb,j=imp(j)
 dt,j=exD(j,tr);dst,j=exD(j,tsu);wt,fil=g['both_ast'](j);dx,j=allD(fil,x);dy,mat=allD(j,y)
 fw,bw=g['both_ast'](mat);at,meet=imp(fw);assert imp(bw)==(meet,at);r,choice=g['both_ast'](meet);na,b=imp(choice);a,f=imp(na);assert f==('F',)
 for form,row in((at,tr),(r,26),(a,ar),(b,br)):assert g['fv'](form)=={1,row,x,y}
 return {'WellA':wa,'WellB':wb,'WellT':wt,'Filter':fil,'Matrix':mat,'AppT':at,'AppR':r,'Choice':choice,'AppA':a,'AppB':b,'domains':[da,dsa,db,dsb,dt,dst,dx,dy]}
pa=parts(old,(12,21,3,14,22,23,6,7));pb=parts(new,(28,29,30,31,32,33,34,35))
assert pa['AppA']==g['parse'](O,6585)and pa['AppB']==g['parse'](O,6678)and pa['Choice']==g['parse'](O,6679)
ren={12:28,21:29,3:30,14:31,22:32,23:33};moves={}
@lru_cache(None)
def move(a):
 if a[0]in('F','R'):return a
 if a[0]=='I':return('I',move(a[1]),move(a[2]))
 x,b=a[1:];y=ren.get(x,x)
 if y!=x:
  assert y not in g['fv'](b)-{x};moves[x]=moves.get(x,0)+1;b=g['subst'](b,x,y)
 return('Q',y,move(b))
middle=move(old);assert moves=={x:1 for x in ren};pm=parts(middle,(28,29,30,31,32,33,6,7));oldfilter=pm['Filter'];moves_filter={}
@lru_cache(None)
def move_filter(a):
 if a[0]in('F','R'):return a
 if a[0]=='I':return('I',move_filter(a[1]),move_filter(a[2]))
 x,b=a[1:];y={6:34,7:35}.get(x,x)
 if y!=x:
  assert y not in g['fv'](b)-{x};moves_filter[x]=moves_filter.get(x,0)+1;b=g['subst'](b,x,y)
 return('Q',y,move_filter(b))
partial=move_filter(oldfilter);assert moves_filter=={6:1,7:1}and g['fv'](partial)==g['fv'](oldfilter)
@lru_cache(None)
def replace(a):
 if a==oldfilter:return partial
 if a[0]in('F','R'):return a
 if a[0]=='I':return('I',replace(a[1]),replace(a[2]))
 return('Q',a[1],replace(a[2]))
member_middle=replace(middle);pmm=parts(member_middle,(28,29,30,31,32,33,34,35));assert pmm['Filter']==partial
for key in('WellA','WellB','WellT'):assert pmm[key]==pm[key]
assert g['fv'](member_middle)=={1,26}
# Recover exact raw source IDs by structural matching in the frozen DAG.
def field_ids(c,root,labels):
 ts=c['terms'];ff=next(i for i,t in enumerate(ts)if t==['NUM',1])
 def imp(i):assert ts[i][0]=='I';return ts[i][1:]
 def both(i):p,f=imp(i);assert f==ff;a,n=imp(p);b,f=imp(n);assert f==ff;return a,b
 def allD(i,z):assert ts[i][0]=='Q'and ts[ts[i][1]]==['NUM',z];return imp(ts[i][2])
 def exD(i,z):q,f=imp(i);assert f==ff and ts[q][0]=='Q'and ts[ts[q][1]]==['NUM',z];b,f=imp(ts[q][2]);assert f==ff;return both(b)
 ar,asu,br,bsu,tr,tsu,x,y=labels
 da,j=allD(root,ar);dsa,j=allD(j,asu);wa,j=imp(j);db,j=allD(j,br);dsb,j=allD(j,bsu);wb,j=imp(j)
 dt,j=exD(j,tr);dst,j=exD(j,tsu);wt,fil=both(j);dx,j=allD(fil,x);dy,mat=allD(j,y);fw,bw=both(mat);at,meet=imp(fw);assert imp(bw)==[meet,at];r,ch=both(meet);na,b=imp(ch);a,f=imp(na);assert f==ff
 return {'WellA':wa,'WellB':wb,'WellT':wt,'Filter':fil,'Matrix':mat,'AppT':at,'AppR':r,'Choice':ch,'AppA':a,'AppB':b,'domains':[da,dsa,db,dsb,dt,dst,dx,dy]}
oldparts=field_ids(O,oid,(12,21,3,14,22,23,6,7));newparts=field_ids(S,nid,(28,29,30,31,32,33,34,35))
for key in pa:
 if key!='domains':assert g['subst'](g['parse'](O,oldparts[key]),17,26)==pa[key]and g['parse'](S,newparts[key])==pb[key]
