"""One exact sourcePS1071 -> C1PS7436 consumer with recursive actual replay."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';START=time.monotonic()
P0='869a75a3c4820ca04196b380feb810a6deb37e98f4a99a01f441ba10d6c4f12e';ALPHA='046c784f64ea1e0c362c7caf1ff6dc7a427afb11ce5411a19cbbb9a8edc06f3b';OPS='6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a'
REPLAY={'p0':['review_old_side_ps_p0_assembly.py','90baf19429172716b8f1b9ed1bbdac2fb74341107b6494c62819b704df9e5ec9','out=check(C);negative=[]'],'support_alpha':['review_old_side_ps_support_alpha.py','d74ee6b97d35e33741b0bc3591defe1c8d422aeebcc323251262fbcedead0572','calls=check(C,True);neg=[]']}
GATES={'p0':['old-side-ps-p0-assembly-independent-review.txt','62d66514ed4192c9b2b965128fb7055415356da0d891b6588dbd3a300dd7057d','old-side-ps-p0-assembly-independent-check.json','6b4383b297442e2e5c72a176b8c5fb03683127b148f0851ffe6738a4ba2bd3dd'],'support_alpha':['old-side-ps-support-alpha-independent-review.txt','c98d426b7d76874c24407f8144e804a684a33619af62c296768da73f84e279c4','old-side-ps-support-alpha-independent-check.json','7e1ae3bd59a7998276db4aa57646e1bd4eab06f8583064ab84d7fadd998260e7']}
for key,v in GATES.items():
 for i in(0,2):assert hashlib.sha256((E/v[i]).read_bytes()).hexdigest()==v[i+1]
 report=json.loads((E/v[2]).read_bytes());assert report['status']=='INDEPENDENT_FINITE_LINKED_NATIVE_PASS'and report['certificate_sha256']==({'p0':P0,'support_alpha':ALPHA}[key])
# Complete positive independent readers run in this one process. No negative sections or writes.
envs={}
for key,(filename,pin,marker)in REPLAY.items():
 path=E/filename;raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin
 text=raw.decode('utf-8-sig');assert text.count(marker)==1
 prefix=text.split(marker)[0]+marker.split(';')[0]+'\n'
 env={'__file__':str(path)};exec(compile(prefix,str(path),'exec'),env);envs[key]=env
 assert time.monotonic()-START<25
p=envs['p0'];a=envs['support_alpha'];assert p['CP']==P0 and a['CP']==ALPHA
# Reuse the term carrier and already replayed 99-template operation library of P0.
t=p['t'];node=p['node'];I=p['I'];parts=p['parts'];fv=p['fv'];sub=p['sub'];import_terms=p['import_terms'];F=p['F']if 'F'in p else node('NUM',1)
N=lambda n:node('NUM',n);Q=lambda z,b:node('Q',N(z),b);R=lambda x,y:node('R',N(x),N(y))
P0_SOURCE=p['p02'];P0_TARGET=p['p01'];SOURCE_PS=p['ps2'];TARGET_PS=p['ps1'];p0_result=p['out'][-1]
alpha_result=import_terms(a['C'])(a['C']['output']);assert p0_result==I(P0_SOURCE,P0_TARGET)
assert alpha_result==import_terms(a['C'])(a['C']['proof'][14]['formula'])
def allD(j,z):
 assert t[j][0]=='Q'and t[t[j][1]]==('NUM',z);return parts(t[j][2])
D17,SOURCE_Q20=allD(SOURCE_PS,17);D17b,TARGET_Q21=allD(TARGET_PS,17);assert D17==D17b
assert t[SOURCE_Q20][0]=='Q'and t[t[SOURCE_Q20][1]]==('NUM',20)
BODY=t[SOURCE_Q20][2];BODY_ALIGNED=sub(BODY,20,21);ALIGNED_Q21=Q(21,BODY_ALIGNED)
assert alpha_result==I(SOURCE_Q20,ALIGNED_Q21)
D21,j=parts(BODY_ALIGNED);WELL,j=parts(j);SUBSET,old_tail=parts(j)
d21b,j=allD(TARGET_Q21,21);wellb,j=parts(j);subsetb,new_tail=parts(j)
assert(D21,WELL,SUBSET)==(d21b,wellb,subsetb)and old_tail==P0_SOURCE and new_tail==P0_TARGET
assert D17==Q(2,I(R(1,2),R(17,2)))and D21==Q(2,I(R(1,2),R(21,2)))
assert fv(WELL)=={1,17,21}and fv(SUBSET)=={1,17,40}
assert fv(SOURCE_PS)==fv(TARGET_PS)=={1,40}and fv(P0_SOURCE)==fv(P0_TARGET)=={1,17}
assert p['si'](1071)==SOURCE_PS and p['wi'](7436)==TARGET_PS and p['si'](1068)==BODY
assert p['si'](1065)==P0_SOURCE and p['wi'](7385)==P0_TARGET
GOAL=I(SOURCE_PS,TARGET_PS)
DEFS={'SourcePS1071':SOURCE_PS,'TargetC1PS7436':TARGET_PS,'SourceP0_1065':P0_SOURCE,'TargetP0_7385':P0_TARGET,'SourceSupportQ20':SOURCE_Q20,'AlignedSupportQ21':ALIGNED_Q21,'TargetSupportQ21':TARGET_Q21,'D17':D17,'D21':D21,'Well17_21':WELL,'Subset17_40':SUBSET}
PINS={'p0':{'path':'lanes/logical-basis/bb195-metatheory/native-old-side-ps-p0-forward-linked-certificate.json','sha256':P0},'support_alpha':{'path':'lanes/logical-basis/bb195-metatheory/native-old-side-ps-support-alpha-linked-certificate.json','sha256':ALPHA},'ops':{'path':'lanes/equality-seed/full-q-n-calculus/native-gamma0-congruence-operations-certificate.json','sha256':OPS}}
ALLOWED={'k','nativeS','composition','distribution'}
def native(name,args):
 assert name in ALLOWED
 return p['instance'](OPS,name,args)
rows=[]
def add(rule,args,f,**kw):rows.append({'rule':rule,'args':list(args),'formula':f,**kw});return len(rows)-1
def call(name,args):return add('CALL',args,native(name,args),parent='ops',export=name)
def mp(x,y):b,c=parts(rows[x]['formula']);assert b==rows[y]['formula'];return add('MP',(x,y),c)
def under(d,r):
 x,y=parts(rows[r]['formula']);c=mp(call('k',[I(x,y),d]),r);return mp(call('nativeS',[d,x,y]),c)
def lift(z,r):
 x,y=parts(rows[r]['formula']);g=add('GEN',(N(z),r),Q(z,rows[r]['formula']));return mp(call('distribution',[x,y,N(z)]),g)
def compose(r,s):
 x,y=parts(rows[r]['formula']);yy,z=parts(rows[s]['formula']);assert y==yy;return mp(mp(call('composition',[x,y,z]),r),s)
r=add('IMPORT_CHECKED_P0',(),p0_result)
r=under(SUBSET,r);r=under(WELL,r);r=under(D21,r);r=lift(21,r);assert r==15 and rows[r]['formula']==I(ALIGNED_Q21,TARGET_Q21)
s=add('IMPORT_CHECKED_SUPPORT_ALPHA',(),alpha_result);assert s==16
r=compose(s,r);assert r==19 and rows[r]['formula']==I(SOURCE_Q20,TARGET_Q21)
r=under(D17,r);r=lift(17,r);assert r==26 and len(rows)==27 and rows[r]['formula']==GOAL
# Compact all serialized formulas while preserving earlier row references.
terms=[];pool={}
@lru_cache(None)
def put(j):
 z=t[j];v=z if z[0]=='NUM'else(z[0],put(z[1]),put(z[2]))
 if v not in pool:assert len(terms)<50000;pool[v]=len(terms);terms.append(list(v))
 return pool[v]
srows=[]
for r in rows:
 v=copy.deepcopy(r);v['formula']=put(r['formula'])
 if r['rule']=='CALL':v['args']=[put(x)for x in r['args']]
 elif r['rule']=='GEN':v['args'][0]=put(r['args'][0])
 srows.append(v)
cert={'format':'exact-old-side-full-ps-forward-linked-v1','parent_pins':PINS,'positive_replay_readers':REPLAY,'independent_review_gates':GATES,'source_pins':{'specialization':p['SP'],'C1_witness':p['WP']},'source_positions':{'source_PS':1071,'target_PS':7436,'source_P0':1065,'target_P0':7385,'support_body':1068},'terms':terms,'definitions':{k:put(v)for k,v in DEFS.items()},'proof':srows,'endpoint':26,'output':put(GOAL),'meaning':'Exact sourcePS1071 -> C1PS7436 with free1,40. Actual complete P0 and support-alpha proof components are recursively replayed; three inner antecedents and Q21 lifted, then inner support composed, then D17 and Q17 lifted. No U/X0 or kernel claim.'}
def check(c):
 assert time.monotonic()-START<25
 assert c['format']==cert['format']and c['parent_pins']==PINS and c['positive_replay_readers']==REPLAY and c['independent_review_gates']==GATES and c['source_pins']==cert['source_pins']and c['source_positions']==cert['source_positions']
 assert len(c['terms'])<50000
 for j,v in enumerate(c['terms']):
  if v[0]=='NUM':assert len(v)==2 and type(v[1])is int and v[1]>=0
  else:assert len(v)==3 and v[0]in('I','Q','R','E')and all(type(k)is int and 0<=k<j for k in v[1:])
 conv=import_terms(c);assert{k:conv(v)for k,v in c['definitions'].items()}==DEFS
 done=[];imports=[];gens=[]
 for j,v in enumerate(c['proof']):
  typ=v['rule']
  if typ=='IMPORT_CHECKED_P0':assert v['args']==[];f=p0_result;imports.append((j,typ))
  elif typ=='IMPORT_CHECKED_SUPPORT_ALPHA':assert v['args']==[];f=alpha_result;imports.append((j,typ))
  elif typ=='CALL':assert v['parent']=='ops';f=native(v['export'],[conv(x)for x in v['args']])
  elif typ=='MP':
   x,y=v['args'];assert type(x)is type(y)is int and 0<=x<j and 0<=y<j;b,f=parts(done[x]);assert b==done[y]
  else:
   assert typ=='GEN';z,x=v['args'];assert type(x)is int and 0<=x<j and t[conv(z)][0]=='NUM';f=node('Q',conv(z),done[x]);gens.append((j,t[conv(z)][1],x))
  assert f==conv(v['formula']);done.append(f)
 assert len(done)==27 and c['endpoint']==26 and conv(c['output'])==done[26]==GOAL
 assert imports==[(0,'IMPORT_CHECKED_P0'),(16,'IMPORT_CHECKED_SUPPORT_ALPHA')]and gens==[(13,21,12),(24,17,23)]
 assert done[15]==I(ALIGNED_Q21,TARGET_Q21)and done[19]==I(SOURCE_Q20,TARGET_Q21)
 return done[-1]
check(cert);negative=[]
def insert(c,j):
 ix={tuple(z):k for k,z in enumerate(c['terms'])}
 @lru_cache(None)
 def go(v):
  z=t[v];a=z if z[0]=='NUM'else(z[0],go(z[1]),go(z[2]))
  if a not in ix:ix[a]=len(c['terms']);c['terms'].append(list(a))
  return ix[a]
 return go(j)
def reject(name,edit):
 bad=copy.deepcopy(cert);edit(bad)
 try:check(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('accepted malformed PS consumer',name))
reject('review as proof rule',lambda c:c['proof'][0].__setitem__('rule','REVIEW_PASS'))
reject('open HYP',lambda c:c['proof'][0].__setitem__('rule','HYP'))
reject('swapped component imports',lambda c:c['proof'][16].__setitem__('rule','IMPORT_CHECKED_P0'))
reject('forged alpha hash',lambda c:c['parent_pins']['support_alpha'].__setitem__('sha256','0'*64))
reject('wrong source PS field',lambda c:c['source_positions'].__setitem__('source_PS',7436))
reject('wrong outer domain',lambda c:c['definitions'].__setitem__('D17',c['definitions']['D21']))
reject('wrong subset field',lambda c:c['definitions'].__setitem__('Subset17_40',c['definitions']['Well17_21']))
reject('self MP',lambda c:c['proof'][2]['args'].__setitem__(0,2))
reject('open GEN',lambda c:c['proof'][13]['args'].__setitem__(1,13))
reject('wrong inner GEN',lambda c:c['proof'][13]['args'].__setitem__(0,insert(c,N(20))))
reject('wrong outer GEN',lambda c:c['proof'][24]['args'].__setitem__(0,insert(c,N(21))))
reject('composition direction swapped',lambda c:c['proof'][18]['args'].__setitem__(1,15))
reject('unsupported native export',lambda c:c['proof'][1].__setitem__('export','unprovedGuardLift'))
missing_inner_guard=Q(17,I(D17,Q(21,I(WELL,I(SUBSET,P0_TARGET)))))
for name,f in [('unconditional targetPS',TARGET_PS),('reverse PS',I(TARGET_PS,SOURCE_PS)),('dropped source outer domain',I(Q(17,SOURCE_Q20),TARGET_PS)),('omitted target inner guard',I(SOURCE_PS,missing_inner_guard))]:reject(name,lambda c,f=f:c.__setitem__('output',insert(c,f)))
# Both imported linked components are genuinely checked, not accepted by endpoint metadata.
bad=copy.deepcopy(p['C']);j=next(j for j,r in enumerate(bad['proof'])if r['rule']=='MP');bad['proof'][j]['args'][0]=j
try:p['check'](bad)
except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append('corrupted actual P0 linked proof')
else:raise AssertionError('bad P0 import accepted')
bad=copy.deepcopy(a['C']);bad['proof'][11]['args'][1]=11
try:a['check'](bad)
except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append('corrupted actual support-alpha linked proof')
else:raise AssertionError('bad alpha import accepted')
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(t)<50000 and time.monotonic()-START<25 and len(negative)==19
output=H/'native-old-side-full-ps-forward-linked-certificate.json'
with output.open('xb')as f:f.write(raw)
assert check(json.loads(output.read_bytes()))==GOAL
native_files=p['native_checks']+a['native'];assert len({r['sha256']for r in native_files})==12
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'ACTUAL_FULL_OLD_SIDE_PS_FORWARD_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'bytes':len(raw),'serialized_terms':len(terms),'working_terms':len(t),'native_parent_replays':native_files,'unique_native_libraries':12,'component_link_rows':[102,15],'new_rows':27,'source_positions':cert['source_positions'],'free_labels':[1,40],'fields_match':['D17','D21','Well(17,21)','Subset(17,40)'],'closed_GENs':[[13,21,12],[24,17,23]],'negative_controls':negative,'saved_JSON_readback':True,'seconds':time.monotonic()-START,'scope':'Exact full sourcePS1071 -> C1PS7436 only. No U/X0, cloud/Lean work or kernel result.'}
with(H/'native-old-side-full-ps-forward-linked-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k!='native_parent_replays'},indent=2))
