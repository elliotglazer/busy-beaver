"""Exact source-only setup for forward output-PT Gamma8."""
from pathlib import Path
from functools import lru_cache
import ast,copy,json,hashlib,time
OUT=Path(__file__).resolve().parent;W=OUT.parents[2]
p=OUT/'setup_native_u_pt_gamma0.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='4ccacb519ab8190e8f1fdb17aa7c0eaf464f8220a48c561d30a860e433909368'
e={'__file__':str(p)};exec(compile(p.read_text(encoding='utf-8-sig').split("old=g['subst']")[0],str(p),'exec'),e)
g=e['g'];S=e['S'];O=e['O'];U=e['U'];intake=e['intake'];UPIN=e['UPIN'];INTAKEPIN=e['INTAKEPIN']
np=g['pfields'](S,13164);op=g['pfields'](U,1214);oid,nid=op['Gamma'][8],np['Gamma'][8];assert nid==12966
old=g['subst'](g['parse'](U,oid),17,28);new=g['parse'](S,nid);assert old==g['subst'](g['parse'](O,7161),17,28)
assert g['fv'](old)==g['fv'](new)=={1,28}
full=g['subst'](g['parse'](U,op['P0']),17,28);j=full
for _ in range(8):_,j=g['both_ast'](j)
assert g['both_ast'](j)[0]==old and full==g['parse'](intake,intake['roots']['old_common_P0'])
assert old==g['parse'](intake,intake['clauses'][8]['old_common_conjunct'])and new==g['parse'](intake,intake['clauses'][8]['actual_conjunct'])
assert intake['whole_capture_events']==[[17,28,28,101]]and intake['clauses'][8]['capture_events']==[]
ref=W/'lanes/logical-basis/bb195-metatheory/setup-native-u-ps-gamma8.py';assert hashlib.sha256(ref.read_bytes()).hexdigest()=='8eb1719f41a95738af3b67954b48b64b1605837f5e74eee6ec36a5cf48ed4b27'
src=ref.read_text(encoding='utf-8-sig')
exec(compile(ast.Module(body=[n for n in ast.parse(src).body if isinstance(n,ast.FunctionDef)and n.name in('parts','rawparts')],type_ignores=[]),str(ref),'exec'),globals());field_ids=rawparts
pa=parts(old,(12,21,3,14,22,23,6,7,30));pb=parts(new,(30,31,32,33,34,35,36,37,38))
assert g['fv'](pa['DiagA'])=={1,12,30}and g['fv'](pa['EdgeB'])=={1,3,7,30}
assert g['fv'](pb['DiagA'])=={1,30,38}and g['fv'](pb['EdgeB'])=={1,32,37,38}
ren={12:30,21:31,3:32,14:33,22:34,23:35};moves={}
@lru_cache(None)
def move(a):
 if a[0]in('F','R'):return a
 if a[0]=='I':return('I',move(a[1]),move(a[2]))
 x,b=a[1:];y=ren.get(x,x)
 if y!=x:assert y not in g['fv'](b)-{x};moves[x]=moves.get(x,0)+1;b=g['subst'](b,x,y)
 return('Q',y,move(b))
middle=move(old);assert moves=={x:1 for x in ren};pm=parts(middle,(30,31,32,33,34,35,6,7,101));oldfilter=pm['Filter'];filtermoves={}
@lru_cache(None)
def movefilter(a):
 if a[0]in('F','R'):return a
 if a[0]=='I':return('I',movefilter(a[1]),movefilter(a[2]))
 x,b=a[1:];y={6:36,7:37,101:38}.get(x,x)
 if y!=x:assert y not in g['fv'](b)-{x};filtermoves[x]=filtermoves.get(x,0)+1;b=g['subst'](b,x,y)
 return('Q',y,movefilter(b))
partial=movefilter(oldfilter);assert filtermoves=={6:1,7:1,101:1}
@lru_cache(None)
def replace(a):
 if a==oldfilter:return partial
 if a[0]in('F','R'):return a
 if a[0]=='I':return('I',replace(a[1]),replace(a[2]))
 return('Q',a[1],replace(a[2]))
member_middle=replace(middle);pmm=parts(member_middle,(30,31,32,33,34,35,36,37,38))
for k in('WellA','WellB','WellT'):assert pmm[k]==pm[k]and 6 in g['labs'](pmm[k])and 7 in g['labs'](pmm[k])
assert g['fv'](member_middle)=={1,28}
oldparts=field_ids(O,7161,(12,21,3,14,22,23,6,7,30));newparts=field_ids(S,12966,(30,31,32,33,34,35,36,37,38))
for k in pa:
 if k!='domains':assert g['subst'](g['parse'](O,oldparts[k]),17,28)==pa[k]and g['parse'](S,newparts[k])==pb[k]

# Prove concrete identity of reusable Gamma2 leaves, no inferred label transport.
q=OUT/'setup_native_u_pt_gamma2.py';assert hashlib.sha256(q.read_bytes()).hexdigest()=='0fbbe8d1ccfcb6eadc7275f590e131193582f3ca88987c28eceb05202d9488df'
comparison={'__file__':str(q)};exec(compile(q.read_text(encoding='utf-8-sig'),str(q),'exec'),comparison)
for field in('WellA','WellB','WellT','AppT','AppR'):
 assert pmm[field]==comparison['pmm'][field]and pb[field]==comparison['pb'][field]
assert pmm['domains'][:8]==comparison['pmm']['domains']and pb['domains'][:8]==comparison['pb']['domains']
assert pmm['Nb']==g['nb'](100,36,37)and pb['Nb']==g['nb'](4096,36,37)
