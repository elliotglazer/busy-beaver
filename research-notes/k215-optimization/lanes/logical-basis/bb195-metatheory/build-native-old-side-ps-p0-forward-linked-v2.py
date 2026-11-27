"""Exact old-side PS P0 conjunction with actual finite child replay."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';START=time.monotonic()
MANIFEST='c7079206ea6e4a5f7e8b0ec226c11e6e1d208b1a234e9ce0c0baa209a65d6e40'
def load(path,pin):
 raw=path.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
m=load(H/'old-side-ps-assembly-input-manifest.json',MANIFEST)
reviews={}
for item in m['unique_native_children']:
 r=item.get('independent_review')
 if r is None:
  assert item['indices']==[10];r={'path':'lanes/equality-seed/full-q-n-calculus/old-side-ps-gamma10-independent-review.txt','sha256':'6e95529c8029535427eb123c6bad23749dd961eae9b452e8a100e49e75deb4ca'}
 assert hashlib.sha256((W/r['path']).read_bytes()).hexdigest()==r['sha256'];reviews[item['sha256']]=r
seed=H/'build-native-old-side-ps-gamma4-forward.py';SEED='142bc9d9355aefd3f6e1131c7b9adaefb9232ba3aa9808b6ff3355af7a4469f6';assert hashlib.sha256(seed.read_bytes()).hexdigest()==SEED
se={'__file__':str(seed)};exec(compile(seed.read_text(encoding='utf-8-sig').split('\nstart=time.monotonic();steps.clear()')[0],str(seed),'exec'),se)
sp,w=se['sp'],se['w'];assert se['p02']==1065 and se['p01']==7385 and se['ps2']==1071 and se['ps1']==7436
ct=[];idx={}
def mk(*t):
 if t not in idx:assert len(ct)<50000;idx[t]=len(ct);ct.append(t)
 return idx[t]
N=lambda n:mk('NUM',n);I=lambda a,b:mk('I',a,b);F=N(1)
def it(c,j,args=()):
 bd=dict(args)
 @lru_cache(None)
 def go(k):
  if k in bd:return bd[k]
  t=c['terms'][k]
  if t[0]=='NUM':return mk(*t)
  assert t[0]in('I','Q','R','E');return mk(t[0],go(t[1]),go(t[2]))
 return go(j)
def imp(j):assert ct[j][0]=='I';return ct[j][1:]
def conj(j):
 a,z=imp(j);assert z==F;a,b=imp(a);b,z=imp(b);assert z==F;return a,b
def split11(j):
 gs=[];suffix=[j]
 for _ in range(10):a,j=conj(j);gs.append(a);suffix.append(j)
 return gs+[j],suffix
old=it(sp,1065);new=it(w,7385);olds,oldrests=split11(old);news,newrests=split11(new)
assert olds==[it(sp,j)for j in m['source_clause_order']]and news==[it(w,j)for j in m['target_clause_order']]
assert se['fv'](se['parse'](sp,1065))==se['fv'](se['parse'](w,7385))=={1,17}
p=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(p.read_bytes()).hexdigest()==RP;body=[]
for st in ast.parse(p.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(p)};exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay'];cache={};native_checks=[]
def native(pin,path):
 if pin in cache:return cache[pin]
 assert time.monotonic()-START<25
 c=load(W/path,pin);assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 proved,sz,dp,count=replay(c);assert not count.get('CODE_ALIAS_R00',0)
 cache[pin]=(c,proved);native_checks.append({'sha256':pin,'path':path,'templates':len(proved),'rows':sum(len(s['proof'])for s in c['templates'])});return c,proved
def formula(pin,path,name,args):
 c,proved=native(pin,path);s=proved[name];assert len(args)==len(s['parameters'])and not s['guards'];bd=tuple(zip(s['parameters'],args))
 for x,y in s['disequalities']:
  a,b=ct[it(c,x,bd)],ct[it(c,y,bd)];assert a[0]==b[0]=='NUM'and a[1]!=b[1]
 return it(c,s['output'],bd)
checked={};pins={}
for item in m['children']:
 k=item['index'];pin=item['certificate_sha256'];assert k==len(checked)and pin in reviews
 c,proved=native(pin,item['path']);f=formula(pin,item['path'],item['native_export'],[]);assert f==I(olds[k],news[k])
 checked[k]=f;pins['gamma'+str(k)]={'path':item['path'],'certificate_sha256':pin,'native_export':item['native_export']}
OP='6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a';OPPATH='lanes/equality-seed/full-q-n-calculus/native-gamma0-congruence-operations-certificate.json';native(OP,OPPATH);pins['ops']={'path':OPPATH,'certificate_sha256':OP}
rows=[]
def call(name,args):
 f=formula(OP,OPPATH,name,args);rows.append({'rule':'CALL','parent':'ops','export':name,'args':list(args),'formula':f});return len(rows)-1
def mp(p,q):
 a,b=imp(rows[p]['formula']);assert a==rows[q]['formula'];rows.append({'rule':'MP','args':[p,q],'formula':b});return len(rows)-1
def imap(a,ap,b,bp,p,q):return mp(mp(call('gamma0ImplicationCongruence',[a,ap,b,bp]),p),q)
idF=call('gamma0Identity',[F]);proofs=[]
for k in range(11):rows.append({'rule':'IMPORT_CHECKED_GAMMA','index':k,'formula':checked[k]});proofs.append(len(rows)-1)
last=proofs[10];steps=[]
for k in reversed(range(10)):
 a,ap=olds[k],news[k];b,bp=oldrests[k+1],newrests[k+1]
 nq=imap(bp,b,F,F,last,idF);mid=imap(ap,a,I(bp,F),I(b,F),proofs[k],nq);last=imap(I(a,I(b,F)),I(ap,I(bp,F)),F,F,mid,idF)
 assert rows[last]['formula']==I(oldrests[k],newrests[k]);steps.append({'index':k,'row':last,'source_suffix':oldrests[k],'target_suffix':newrests[k]})
assert len(rows)==102 and rows[last]['formula']==I(old,new)
terms=[];pool={}
@lru_cache(None)
def put(j):
 t=ct[j];z=t if t[0]=='NUM'else(t[0],put(t[1]),put(t[2]))
 if z not in pool:pool[z]=len(terms);terms.append(list(z))
 return pool[z]
srows=[]
for r in rows:
 v=copy.deepcopy(r);v['formula']=put(r['formula'])
 if r['rule']=='CALL':v['args']=[put(a)for a in r['args']]
 srows.append(v)
defs={'SourceP0':put(old),'TargetP0':put(new),'source_clauses':[put(a)for a in olds],'target_clauses':[put(a)for a in news]}
ssteps=[{**s,'source_suffix':put(s['source_suffix']),'target_suffix':put(s['target_suffix'])}for s in steps]
cert={'format':'old-side-ps-p0-eleven-conjunct-linked-v1','terms':terms,'parent_pins':pins,'proof':srows,'endpoint':last,'output':put(I(old,new)),'definitions':defs,'conjunction_steps':ssteps,'source_pins':{'specialization':m['source_specialization_sha256'],'C1_witness':m['C1_witness_sha256']},'source_terms':{'source_PS':1071,'target_PS':7436,'source_P0':1065,'target_P0':7385},'input_manifest_sha256':MANIFEST,'independent_review_gates':reviews,'meaning':'Exact sourceP0_1065 to C1P0_7385, free1,17. All11 imports abbreviate actually replayed closed native proofs; no receipt is a proof premise. Ten paid right-associated conjunction maps. Full outerP/PS/U not claimed.'}
def check(c):
 assert time.monotonic()-START<25
 assert c['parent_pins']==pins and c['source_pins']==cert['source_pins']and c['source_terms']==cert['source_terms']and c['input_manifest_sha256']==MANIFEST and c['independent_review_gates']==reviews
 assert c['definitions']==defs and c['conjunction_steps']==ssteps
 out=[];imports=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='IMPORT_CHECKED_GAMMA':
   k=r['index'];assert type(k)is int and 0<=k<11;f=checked[k];imports.append(k)
  elif r['rule']=='CALL':
   assert r['parent']=='ops'and r['export']in('gamma0Identity','gamma0ImplicationCongruence');f=formula(OP,OPPATH,r['export'],[it(c,a)for a in r['args']])
  else:
   assert r['rule']=='MP';p,q=r['args'];assert type(p)is type(q)is int and 0<=p<j and 0<=q<j;a,f=imp(out[p]);assert a==out[q]
  assert f==it(c,r['formula']);out.append(f)
 assert imports==list(range(11))and len(out)==102 and c['endpoint']==101 and it(c,c['output'])==out[-1]==I(old,new)
check(cert);negative=[]
def reject(name,edit):
 bad=copy.deepcopy(cert);edit(bad)
 try:check(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('accepted malformed assembly',name))
reject('unverified child index',lambda c:c['proof'][1].__setitem__('index',11))
reject('Gamma10 replaced by9',lambda c:c['proof'][11].__setitem__('index',9))
reject('invented AXIOM',lambda c:c['proof'][1].__setitem__('rule','AXIOM'))
reject('forged child hash',lambda c:c['parent_pins']['gamma10'].__setitem__('certificate_sha256','0'*64))
reject('missing final clause',lambda c:c['proof'].pop(11))
reject('wrong source P0',lambda c:c['source_terms'].__setitem__('source_P0',7385))
reject('wrong target scope',lambda c:c['source_terms'].__setitem__('target_P0',13158))
reject('unconditional target',lambda c:c.__setitem__('output',defs['TargetP0']))
reject('wrong output',lambda c:c.__setitem__('output',defs['SourceP0']))
mi=next(j for j,r in enumerate(srows)if r['rule']=='MP')
reject('self MP',lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
reject('wrong final premise',lambda c:c['proof'][-1]['args'].__setitem__(1,1))
reject('wrong association',lambda c:c['conjunction_steps'].reverse())
reject('reverse clause order',lambda c:c['definitions']['source_clauses'].reverse())
reject('unsupported CALL',lambda c:c['proof'][0].__setitem__('export','review_PASS'))
# One actual malformed child is replayed directly, bypassing the successful hash cache.
child=copy.deepcopy(cache[m['children'][10]['certificate_sha256']][0]);r=child['templates'][-1];j=next(j for j,z in enumerate(r['proof'])if z['rule']=='MP');r['proof'][j]['args'][0]=j
try:replay(child)
except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append('malformed actual Gamma10 derivation')
else:raise AssertionError('malformed child accepted')
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(ct)<50000 and time.monotonic()-START<25
with(H/'native-old-side-ps-p0-forward-linked-certificate.json').open('xb')as f:f.write(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'ACTUAL_OLD_SIDE_PS_P0_FINITE_ASSEMBLY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'manifest_sha256':MANIFEST,'bytes':len(raw),'terms':len(terms),'working_terms':len(ct),'rows':len(srows),'native_parent_checks':native_checks,'unique_native_libraries':len(native_checks),'actual_clause_imports':11,'conjunction_maps':10,'independent_review_gates':reviews,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':cert['meaning']}
with(H/'native-old-side-ps-p0-forward-linked-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k not in('independent_review_gates','native_parent_checks')},indent=2))
