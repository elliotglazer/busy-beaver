from pathlib import Path
from functools import lru_cache
import ast,copy,hashlib,json,time
H=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes\equality-seed\full-q-n-calculus')
reader=H/'review_native_r00_erasure.py';part=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 part.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=part,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
start=time.monotonic();passed=[];rejected=[]
for kind,pin in [('edge','27cb7337c33983697165377ac92a3602424026d790afe3136ec281237d138ea5')]:
 p=H/('native-c2-gamma9-inner-'+kind+'-app-certificate.json');assert hashlib.sha256(p.read_bytes()).hexdigest()==pin
 base=json.loads(p.read_text())
 for direction in (97,98):
  for value in (26,28,34,5,35):
   c=copy.deepcopy(base);ts=c['terms'];ix={tuple(t):i for i,t in enumerate(ts)}
   def T(k,*a):
    t=(k,*a)
    if t not in ix:ix[t]=len(ts);ts.append(list(t))
    return ix[t]
   sc=c['templates'][direction];row=sc['parameters'][0]
   @lru_cache(None)
   def inst(j):
    if j==row:return T('NUM',value)
    t=ts[j]
    if t[0] in ('I','Q','R','E'):return T(t[0],inst(t[1]),inst(t[2]))
    return j
   out=inst(sc['output']);ds=[[inst(a),inst(b)] for a,b in sc['disequalities']]
   ds=[p for p in ds if p[0]!=p[1]]
   c['templates'].append({'name':'closedGamma9Inner'+kind+str(direction)+'Row'+str(value),'parameters':[],'guards':[],'disequalities':ds,'output':out,'proof':[{'rule':'CALL','args':[sc['name'],[T('NUM',value)],[]],'formula':out}],'endpoint':0})
   key=[kind,sc['name'],value]
   try:replay(c)
   except (AssertionError,ValueError,KeyError):
    assert value in (5,35);rejected.append(key)
   else:
    assert value not in (5,35);passed.append(key)
   assert time.monotonic()-start<25
report={'status':'ACTUAL_NATIVE_CALL_REGRESSION_PASS','passed':passed,'rejected':rejected,'seconds':time.monotonic()-start,'scope':'Both directions of the exact Gamma9 inner-edge App schema. No false guard assumptions; no proof-tree expansion.'}
out=H/'native-c2-gamma9-inner-app-call-regression.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))

