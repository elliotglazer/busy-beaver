"""One-process exact-C2 positive replay. No receipt-based proof imports."""
from pathlib import Path
from functools import lru_cache
import ast,builtins,copy,hashlib,json,marshal,pickle,sys,time,types
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';K=W/'lanes/k214-lean'
START=time.monotonic();saved_exec=builtins.exec;memo={};stats={'hits':0,'misses':0};seen={}
def digest_code(f):return hashlib.sha256(marshal.dumps(f.__code__)).hexdigest()
def memo_replay(f):
 if getattr(f,'_c2_memo',False):return f
 # Include the native reader and every arithmetic/source constructor helper.
 helpers=tuple(sorted((k,digest_code(v)) for k,v in f.__globals__.items() if isinstance(v,types.FunctionType) and k in ('expected_gate','gate','I','Q','R','Eq','N','And','Ex')))
 semantic=(digest_code(f),helpers)
 def cached(c):
  raw=pickle.dumps(c,protocol=5);key=(semantic,hashlib.sha256(raw).hexdigest())
  if key in memo:stats['hits']+=1;return memo[key]
  result=f(c);memo[key]=result;stats['misses']+=1;return result
 cached._c2_memo=True
 return cached
def fixed_exec(code,globals_=None,locals_=None,**kwargs):
 if globals_ is None:
  frame=sys._getframe(1);globals_=frame.f_globals
  if locals_ is None:locals_=frame.f_locals
 if locals_ is None:locals_=globals_
 # The same loader reaches only the three pinned positive reader prefixes.
 globals_['exec']=fixed_exec
 result=saved_exec(code,globals_,locals_,**kwargs)
 for env in (globals_,locals_):
  for n in ('replay','replay_alias'):
   f=env.get(n)
   if isinstance(f,types.FunctionType):env[n]=memo_replay(f)
  ns=env.get('ns')
  if isinstance(ns,dict):
   for n in ('replay','replay_alias'):
    f=ns.get(n)
    if isinstance(f,types.FunctionType):ns[n]=memo_replay(f)
 return result
def prefix(path,pin):
 raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin
 text=raw.decode('utf-8-sig');assert text.count('\nnegative=[]')==1
 env={'__file__':str(path),'exec':fixed_exec};fixed_exec(compile(text.split('\nnegative=[]')[0],str(path),'exec'),env);return env
sys.argv=[str(M/'check-whole-c2-u-forward-independent.py'),'2b7f0c3c760222d6590cca99f828b8f69859f609d588a74e342407a16c094bf','lanes/q-machine/viable-alternative/whole-output-pt-independent-review.txt','6fd66954222e92d09e48a72cedd2e277894823a2dd64d90a9bf39c4de32c5bcc']
# Exact whole-U hash, kept separately to reject malformed command arguments.
sys.argv[1]='2b7f0c3c760222d6590cca99f8284b8f69859f609d588a74e342407a16c094bf'
u=prefix(M/'check-whole-c2-u-forward-independent.py','d1ce4a41a75d5d07be86098f4c15bc419d076332ebb258b06dfaec7dd0514b18')
seen['U']=time.monotonic()-START;print(json.dumps({'stage':'U','seconds':seen['U'],'memo':stats}),flush=True)
p=prefix(K/'check-shallow-whole-p-independent.py','76a754d51f09ccd89e0bbc7f8717020a57a14721a41867446894feeeb167a492')
seen['P']=time.monotonic()-START;print(json.dumps({'stage':'P','seconds':seen['P'],'memo':stats}),flush=True)
w=prefix(M/'check-c2-partial-canonical-witness-independent.py','97a7a9ad345820f4d07158064668b9e2c02c15508331a28ef6af4b5c466e893a')
seen['witness']=time.monotonic()-START
print(json.dumps({'seconds':seen,'memo':stats,'entries':len(memo)}))
