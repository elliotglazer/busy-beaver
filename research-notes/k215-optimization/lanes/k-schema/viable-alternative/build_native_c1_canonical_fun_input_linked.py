"""Five-row C1 canonical Fun input link with replayed finite child proofs."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import json,hashlib,copy,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';START=time.monotonic()
pins={'range':'81e30fb2892303a5947e6ac4ea74237f1150fb661434da1da2df6c6265f4b1c6','total':'9118b4d8a643da3204074138ebf374fecf5905c54b903317f2e6a8d35e4a10ec','adapter':'dffbc09ccc49a8c36cb8d68c8d14f995539387f6cf3bc67245da2e05d851993f'}
paths={'range':H/'native-c1-canonical-range-input-certificate.json','total':H/'native-c1-canonical-total-input-certificate.json','adapter':E/'native-c2-conjunction-adapter-certificate.json'}
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
parents={k:load(paths[k],v)for k,v in pins.items()}
exports={'range':'canonicalC1Range23X17Y19ToOldCompositionRange','total':'canonicalC1Total23X17Y19ToOldCompositionTotal','adapter':'nativeConjunctionMapForC2'}
x=load(H/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f');w=load(H/'native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86')
reader=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);replay=env['ns']['replay'];verified={}
for k,c in parents.items():done,_,_,_=replay(c);verified[k]=done
terms=[];pool={}
def mk(k,*a):
 key=(k,*a)
 if key not in pool:assert len(terms)<12000;pool[key]=len(terms);terms.append(list(key))
 return pool[key]
def im(c,j,binding=None):
 binding=binding or {};memo={}
 def go(i):
  if i in binding:return binding[i]
  if i in memo:return memo[i]
  z=c['terms'][i]
  if z[0]=='NUM':v=mk(*z)
  else:assert z[0]in('I','R','E','Q');v=mk(z[0],go(z[1]),go(z[2]))
  memo[i]=v;return v
 return go(j)
F=mk('NUM',1);I=lambda a,b:mk('I',a,b);AND=lambda a,b:I(I(a,I(b,F)),F)
cr=im(parents['range'],parents['range']['definitions']['CanonicalC1Range23X17Y19']);oldr=im(parents['range'],parents['range']['definitions']['OldCompositionRange23X17Y19']);ct=im(parents['total'],parents['total']['definitions']['CanonicalC1Total23X17Y19']);oldt=im(parents['total'],parents['total']['definitions']['OldCompositionTotal23X17Y19'])
canonical=AND(cr,ct);old=AND(oldr,oldt)
assert canonical==im(x,8258)and old==im(w,w['definitions']['Fun_f31_X11_Y34'])==im(w,34019)
@lru_cache(None)
def fv(i):
 z=terms[i]
 if z[0]=='NUM':assert z[1]==1;return frozenset()
 if z[0]=='R':return frozenset(terms[j][1]for j in z[1:])
 if z[0]=='I':return fv(z[1])|fv(z[2])
 assert z[0]=='Q';return fv(z[2])-{terms[z[1]][1]}
assert fv(ct)==fv(oldt)=={1,17,23}and fv(canonical)==fv(old)=={1,17,19,23}
def callout(alias,name,args):
 assert name==exports[alias];s=verified[alias][name];assert len(args)==len(s['parameters'])and not s['guards'];binding=dict(zip(s['parameters'],args))
 for a,b in s['disequalities']:
  u,v=terms[im(parents[alias],a,binding)],terms[im(parents[alias],b,binding)];assert u[0]==v[0]=='NUM'and u[1]!=v[1]
 return im(parents[alias],s['output'],binding)
rows=[]
def call(alias,args=()):
 f=callout(alias,exports[alias],list(args));rows.append({'rule':'CALL','parent':alias,'export':exports[alias],'args':list(args),'formula':f});return len(rows)-1
def mp(ma,mi):
 z=terms[rows[ma]['formula']];assert z[0]=='I'and z[1]==rows[mi]['formula'];rows.append({'rule':'MP','args':[ma,mi],'formula':z[2]});return len(rows)-1
p=call('adapter',(cr,oldr,ct,oldt));r=call('range');p=mp(p,r);t=call('total');p=mp(p,t);assert p==4 and rows[p]['formula']==I(canonical,old)
link={'format':'concrete-c1-canonical-fun-input-linked-native-v1','parent_pins':pins,'exports':exports,'terms':terms,'proof':rows,'endpoint':4,'output':I(canonical,old),'definitions':{'CanonicalC1Fun23X17Y19':canonical,'OldCompositionFun23X17Y19':old,'CanonicalRange':cr,'OldRange':oldr,'CanonicalTotal':ct,'OldTotal':oldt},'full_x0_sha256':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','actual_witness_sha256':'4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86','meaning':'Canonical input Fun8258 implies the exact old Fun34019 premise of the actual C1 witness. Both child proofs are replayed, then consumed by a proved conjunction map. Pending independent child/link acceptance; no full C1/output conversion claim.'}
def check(c):
 assert c['parent_pins']==pins and c['exports']==exports and c['terms']==terms and c['definitions']==link['definitions'] and c['full_x0_sha256']==link['full_x0_sha256']and c['actual_witness_sha256']==link['actual_witness_sha256']
 done=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':f=callout(r['parent'],r['export'],r['args'])
  else:
   assert r['rule']=='MP';a,b=r['args'];assert 0<=a<j and 0<=b<j;z=terms[done[a]];assert z[0]=='I'and z[1]==done[b];f=z[2]
  assert f==r['formula'];done.append(f)
 assert c['endpoint']==4 and len(done)==5 and done[4]==c['output']==I(canonical,old)
check(link);negative=[]
def bad(label,edit):
 c=copy.deepcopy(link);edit(c)
 try:check(c)
 except (AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError(label)
bad('wrong Total pin',lambda c:c['parent_pins'].__setitem__('total','0'*64))
bad('missing child',lambda c:c['proof'][3].__setitem__('export','assumed_Total'))
bad('wrong Range direction',lambda c:c['proof'][0]['args'].__setitem__(0,oldr))
bad('wrong Total direction',lambda c:c['proof'][0]['args'].__setitem__(2,oldt))
bad('wrong first MP',lambda c:c['proof'][2]['args'].__setitem__(1,0))
bad('wrong last MP',lambda c:c['proof'][4]['args'].__setitem__(1,1))
bad('self MP',lambda c:c['proof'][4]['args'].__setitem__(0,4))
bad('open HYP',lambda c:c['proof'][1].__setitem__('rule','HYP'))
bad('wrong canonical field',lambda c:c['definitions'].__setitem__('CanonicalC1Fun23X17Y19',old))
bad('wrong source witness',lambda c:c.__setitem__('actual_witness_sha256','0'*64))
bad('bare old Fun conclusion',lambda c:c.__setitem__('output',old))
assert time.monotonic()-START<25
raw=(json.dumps(link,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20
out=H/'native-c1-canonical-fun-input-linked-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C1_CANONICAL_FUN_LINKED_NATIVE_PASS_PENDING_CHILD_AND_LINK_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'rows':5,'parents':pins,'negative_controls':negative,'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'child_status':'Actual native proofs consumed; no independent acceptance is inferred from this producer receipt.'}
out=H/'native-c1-canonical-fun-input-linked-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
