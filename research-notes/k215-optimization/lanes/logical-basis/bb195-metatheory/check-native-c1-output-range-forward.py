"""Supplemental literal source/output and full-Fun negative check for C1 Range."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent;K=H.parents[2]/'lanes/k-schema/viable-alternative';start=time.monotonic()
def load(p,pin):
 b=p.read_bytes();assert len(b)<3*1048576 and hashlib.sha256(b).hexdigest()==pin;return json.loads(b)
CP='7251d5460b2b64cf68043fe043c614507c8b415851563fc4180ac8630f4e609d'
C=load(H/'native-c1-output-range-forward-certificate.json',CP);P=load(K/'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c');O=load(K/'native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86');S=load(K/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')
assert C['terms'][:len(P['terms'])]==P['terms']and C['templates'][:97]==P['templates']and len(C['templates'])==98
rp=H/'check-native-library-q218.py';body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay']
def importer(c):
 ts=c['terms'];pool={tuple(t):i for i,t in enumerate(ts)}
 def term(*z):
  if z not in pool:pool[z]=len(ts);ts.append(list(z))
  return pool[z]
 def src(c,j):
  @lru_cache(None)
  def go(k):
   t=c['terms'][k];return term(*t)if t[0]=='NUM'else term(t[0],go(t[1]),go(t[2]))
  return go(j)
 return term,src
c=copy.deepcopy(C);term,src=importer(c);a,b=src(O,34179),src(S,9350)
assert c['definitions']=={'OldC1OutputRange27X17Z21':a,'CanonicalC1OutputRange27X17Z21':b}and c['templates'][-1]['output']==term('I',a,b)
replay(C);negative=[]
for mode in ('actual_full_Fun','input_Fun_Range','reverse_actual_Range','replace_with_Total'):
 c=copy.deepcopy(C);term,src=importer(c)
 if mode=='actual_full_Fun':f=term('I',src(O,34205),src(S,9385))
 elif mode=='input_Fun_Range':f=term('I',src(O,33260),src(S,8142))
 elif mode=='reverse_actual_Range':f=term('I',src(S,9350),src(O,34179))
 else:f=term('I',src(O,34202),src(S,9382))
 sc=c['templates'][-1];sc['output']=f;sc['proof'][sc['endpoint']]['formula']=f
 try:replay(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(mode)
 else:raise AssertionError(('accepted corruption',mode))
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C1_OUTPUT_RANGE_SUPPLEMENTAL_SOURCE_CHECK_PASS','certificate_sha256':CP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'negative_controls':negative,'seconds':time.monotonic()-start,'correction':'Producer control labelled claim_full_Fun actually replaced the conclusion by old Range; this supplement tests the literal full-Fun implication, input-Range confusion and Total instead. Proof bytes are unchanged.'}
assert report['seconds']<25;p=H/'native-c1-output-range-forward-supplemental-check.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
