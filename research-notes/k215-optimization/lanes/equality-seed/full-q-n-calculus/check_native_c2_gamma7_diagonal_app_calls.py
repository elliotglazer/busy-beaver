from pathlib import Path
from functools import lru_cache
import ast,copy,hashlib,json,time
H=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes\equality-seed\full-q-n-calculus')
p=H/'native-c2-gamma7-diagonal-app-certificate.json';assert hashlib.sha256(p.read_bytes()).hexdigest()=='468a03196958f5b36102f515b00f50738013ad3a01349d9d910c7e3c2375b537'
base=json.loads(p.read_text());reader=H/'review_native_r00_erasure.py';part=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 part.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=part,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
start=time.monotonic();good=[];bad=[]
for value in (0,1,2,24,26,28,30,31,33,34,100,4096,5,32):
 c=copy.deepcopy(base);ts=c['terms'];ix={tuple(t):i for i,t in enumerate(ts)}
 def T(k,*a):
  t=(k,*a)
  if t not in ix:ix[t]=len(ts);ts.append(list(t))
  return ix[t]
 sc=c['templates'][97];row=sc['parameters'][0]
 @lru_cache(None)
 def inst(j):
  if j==row:return T('NUM',value)
  t=ts[j]
  if t[0] in ('I','Q','R','E'):return T(t[0],inst(t[1]),inst(t[2]))
  return j
 out=inst(sc['output']);ds=[[inst(a),inst(b)] for a,b in sc['disequalities']]
 # A closed consumer cannot assume a false arithmetic disequality.
 ds=[p for p in ds if p[0]!=p[1]]
 c['templates'].append({'name':'closedGamma7AppRow'+str(value),'parameters':[],'guards':[],'disequalities':ds,'output':out,'proof':[{'rule':'CALL','args':[sc['name'],[T('NUM',value)],[]],'formula':out}],'endpoint':0})
 try:replay(c)
 except (AssertionError,ValueError,KeyError):
  assert value in (5,32);bad.append(value)
 else:
  assert value not in (5,32);good.append(value)
 assert time.monotonic()-start<25
r={'status':'BOUNDED_EXACT_CALL_GUARD_REGRESSION_PASS','parent_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'accepted_rows':good,'rejected_rows':bad,'seconds':time.monotonic()-start,'note':'The earlier producer controls labelled forbidden symbolic row only removed the parameter list. This separate check actually instantiates the CALL, removes unsatisfiable reflexive guard assumptions, and rejects rows5/32 at the native CALL.'}
out=H/'native-c2-gamma7-app-call-regression.json';assert not out.exists();out.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))

