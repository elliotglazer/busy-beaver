"""Bounded exact reverse Gamma1 leaf in actual U input P(S)."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
OUT=Path(__file__).resolve().parent;W=OUT.parents[2];Q=W/'lanes/q-machine/viable-alternative'
seed=Q/'build_native_u_ps_gamma4_reverse.py';PIN='196057688cf34a478e646c1e8eec00665d31eda2c0d2ae9effcc4c831f0641af';assert hashlib.sha256(seed.read_bytes()).hexdigest()==PIN
g={'__file__':str(seed)};exec(compile(seed.read_text().split('\ntry:\n')[0],str(seed),'exec'),g)
start=time.monotonic();g['start']=start;g['START']=start;g['steps'].clear()
O,S=g['old'],g['source'];np,op=g['np'],g['op'];oid,nid=op['Gamma'][1],np['Gamma'][1];assert(oid,nid)==(6649,11556)
old=g['subst'](g['parse'](O,oid),17,26);new=g['parse'](S,nid);assert g['fv'](old)==g['fv'](new)=={1,26}
full=g['subst'](g['parse'](O,7385),17,26);j=full
for _ in range(1):_,j=g['both_ast'](j)
assert g['both_ast'](j)[0]==old
# Exact one-parameter, typed exclusion filter. This pays no inference;
# it checks the intended input/output source formulas before authoring.
def parts(a,labels):
 ar,sr,tr,ts,x,y=labels
 def allD(j,z):assert j[0:2]==('Q',z)and j[2][0]=='I';return j[2][1:]
 def exD(j,z):
  assert j[0]=='I'and j[2]==('F',)and j[1][0:2]==('Q',z);t=j[1][2];assert t[0]=='I'and t[2]==('F',);return g['both_ast'](t[1])
 da,j=allD(a,ar);ds,j=allD(j,sr);assert j[0]=='I';well,j=j[1:];dt,j=exD(j,tr);dst,j=exD(j,ts);wt,fil=g['both_ast'](j)
 dx,j=allD(fil,x);dy,matrix=allD(j,y);fw,bw=g['both_ast'](matrix);assert fw[0]==bw[0]=='I';at,meet=fw[1:];assert bw[1:]==(meet,at);r,diag=g['both_ast'](meet)
 assert g['fv'](at)=={1,tr,x,y}and g['fv'](r)=={1,26,x,y}and g['fv'](diag)=={1,ar,x,y}
 for d,z in zip((da,ds,dt,dst,dx,dy),(ar,sr,tr,ts,x,y)):assert g['fv'](d)=={1,z}
 return {'WellParam':well,'WellOutput':wt,'Filter':fil,'Matrix':matrix,'AppT':at,'AppR':r,'ParameterNegApp':diag}
pa=parts(old,(12,21,22,23,6,7));pb=parts(new,(28,29,30,31,32,33))
assert pa['ParameterNegApp']==('I',g['parse'](O,6585),('F',))
assert g['fv'](pb['ParameterNegApp'])=={1,28,32,33}
# Source endpoint extraction only. No native inference is assumed here.

assert pb['ParameterNegApp'][0]=='I' and pb['ParameterNegApp'][2]==('F',)
