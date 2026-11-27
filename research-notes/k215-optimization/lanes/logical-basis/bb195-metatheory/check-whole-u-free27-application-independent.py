"""Remote-only full replay of the exact four-row whole-U free27 application."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import sys,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';START=time.monotonic()
assert sys.argv[1:]==['--remote-full-replay'],'Full dependency replay is authorized on AWS, not as a local chained run.'
PIN='42ff49e32c11a09e29d0916410d9d0b4c4973ee4e4c45b539450c164029e1ea9'
UPIN='2b7f0c3c760222d6590cca99f8284b8f69859f609d588a74e342407a16c094bf'
SPIN='aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6'
UREADER='d1ce4a41a75d5d07be86098f4c15bc419d076332ebb258b06dfaec7dd0514b18'
SREADER='613c098a8855700ae346d65222e098b9c454f46f7e19e265d8a91e515275b8a7'
def prefix(p,pin,args):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin
 text=raw.decode('utf-8-sig');assert text.count('\nnegative=[]')==1
 oldargv=sys.argv;env={'__file__':str(p)}
 try:
  sys.argv=[str(p),*args]
  exec(compile(text.split('\nnegative=[]')[0],str(p),'exec'),env)
 finally:sys.argv=oldargv
 return env
# These exact independent reader prefixes contain the complete positive source,
# primitive-parent and linked-proof checks. They stop before negative controls
# and writes. No receipt or prior result boolean supplies a theorem.
hu=prefix(H/'check-whole-c2-u-forward-independent.py',UREADER,[UPIN,'lanes/q-machine/viable-alternative/whole-output-pt-independent-review.txt','6fd66954222e92d09e48a72cedd2e277894823a2dd64d90a9bf39c4de32c5bcc'])
assert hu['C']['output']==hu['C']['proof'][hu['C']['endpoint']]['formula']
whole_seconds=time.monotonic()-START
sp=prefix(H/'check-whole-u-specialization22-to27-supplier-independent.py',SREADER,[])
assert time.monotonic()-START<120
ts=sp['ts'];mk=sp['mk'];I=sp['I'];Q=sp['Q'];N=sp['N'];imp=sp['imp'];local=sp['local'];it=sp['it'];A=sp['A'];B=sp['B']
closedH=it(hu['C'],hu['C']['output'])
assert closedH==A and sp['out'][-1]==I(Q(22,A),B)
assert hu['out'][-1]==hu['I'](hu['oldU'],hu['actualU'])
p=E/'native-whole-c2-u-free27-application-linked-certificate.json';raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==PIN
C=json.loads(raw)
pins={'whole_c2_u':UPIN,'specialization':SPIN}
original_root='C:\\Users\\glaze\\Documents\\Codex\\2026-11-12\\k215-optimization\\'
metadata_paths={'whole_c2_u':original_root+'lanes\\k-schema\\viable-alternative\\native-whole-c2-u-forward-linked-certificate.json','specialization':original_root+'lanes\\equality-seed\\full-q-n-calculus\\native-whole-c2-u-specialization22-to27-linked-certificate.json'}
# Original absolute path metadata is retained byte-for-byte in the certificate.
# The actual proof readers resolve fixed relative paths in this pinned bundle.
def check(c):
 assert c['format']=='exact-whole-c2-u-free27-application-linked-v1'and c['parent_pins']==pins and c['parent_paths']==metadata_paths
 cm=local(c);d=c['definitions'];expected={'ActualProvedC2UImplication':A,'GeneralizedProvedImplication':Q(22,A),'SpecializationTheorem':I(Q(22,A),B),'SpecializedFree27Implication':B}
 assert set(d)==set(expected)and{k:cm[d[k]]for k in d}==expected
 out=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='IMPORT_CHECKED_WHOLE_C2_U':
   assert j==0 and set(r)=={'rule','formula'};f=closedH
  elif r['rule']=='IMPORT_CHECKED_SPECIALIZATION':
   assert j==2 and set(r)=={'rule','formula'};f=sp['out'][-1]
  elif r['rule']=='GEN':
   assert j==1;v,k=r['args'];assert k==0 and cm[v]==N(22);f=Q(22,out[k])
  else:
   assert r['rule']=='MP'and j==3 and r['args']==[2,1];a,f=imp(out[2]);assert a==out[1]
  assert f==cm[r['formula']];out.append(f)
 assert len(out)==4 and c['endpoint']==3 and out[-1]==cm[c['output']]==B and sp['fv'](out[-1])=={1,27}
 return out
out=check(C)
negative=[]
def put(c,j):
 tt=c['terms'];pool={tuple(t):k for k,t in enumerate(tt)}
 @lru_cache(None)
 def go(v):
  t=ts[v];z=t if t[0]=='NUM'else(t[0],go(t[1]),go(t[2]))
  if z not in pool:pool[z]=len(tt);tt.append(list(z))
  return pool[z]
 return go(j)
def reject(name,edit):
 c=copy.deepcopy(C);edit(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('corruption accepted',name))
def wrong(c,v):c['output']=put(c,v);c['proof'][-1]['formula']=c['output']
reject('whole H replaced by hypothesis',lambda c:c['proof'][0].__setitem__('rule','HYP'))
reject('specialization replaced by hypothesis',lambda c:c['proof'][2].__setitem__('rule','HYP'))
reject('unresolved status import',lambda c:c['proof'][0].__setitem__('rule','IMPORT_REVIEW_PASS'))
reject('forged H pin',lambda c:c['parent_pins'].__setitem__('whole_c2_u','0'*64))
reject('forged specialization pin',lambda c:c['parent_pins'].__setitem__('specialization','0'*64))
reject('assumed quantified H',lambda c:c['proof'][0].__setitem__('formula',put(c,Q(22,A))))
reject('wrong GEN27',lambda c:c['proof'][1]['args'].__setitem__(0,put(c,N(27))))
reject('cyclic GEN',lambda c:c['proof'][1]['args'].__setitem__(1,1))
reject('MP uses ungeneralized H',lambda c:c['proof'][3]['args'].__setitem__(1,0))
reject('self MP',lambda c:c['proof'][3]['args'].__setitem__(0,3))
reject('capture-unsafe output',lambda c:wrong(c,sp['raw']))
reject('unsubstituted H output',lambda c:wrong(c,A))
reject('conditional supplier claimed as output',lambda c:wrong(c,I(Q(22,A),B)))
assert time.monotonic()-START<120
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_WHOLE_U_FREE27_APPLICATION_REMOTE_FULL_REPLAY_PASS','certificate_sha256':PIN,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'positive_readers':{'whole_U':UREADER,'specialization':SREADER},'parent_pins':pins,'whole_U_positive_seconds':whole_seconds,'substitution':[22,27],'capture':[27,4097],'final_free_labels':[1,27],'application_rows':4,'GEN_label':22,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Actual finite whole-H proof and conditional specialization proof both replayed in this process, followed by closed GEN22 and MP. Exact capture-safe specialized implication proved. No canonical C1 endpoint alpha, fullC1/C2, X0, weak-arithmetic compiler or Lean/MM0 kernel claim.'}
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with(H/'whole-u-free27-application-independent-check.json').open('xb')as f:f.write(raw)
print(json.dumps(report,indent=2))

