"""Concrete 13-row C3 Bij link. --prepare is conditional; --full replays every finite native parent."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,sys,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
MODE=sys.argv[1]if len(sys.argv)>1 else'--prepare';assert MODE in('--prepare','--full');LIMIT=25 if MODE=='--prepare' else 120
pins={'range':'5756b4049053c0711652837f51e32035532c8b622fa3ea65a09dcfea16a3f49e','total':'5c592afccdfb572f4fe0168e6ad4c414aaa3a3b9ec452e997eba1cc2d7691e47','injective':'5ccfaf9f56afa41215d1095115f50dd24f222c31f36b8bfc3ce3a6a60b4daaf7','onto':'8e88d852b4bd76b0c789a95ee6f52fdce8eee78fc9802a0659badc6678e05c9b','adapter':'dffbc09ccc49a8c36cb8d68c8d14f995539387f6cf3bc67245da2e05d851993f'}
paths={k:H/('native-c3-canonical-'+k+'-input-certificate.json')for k in('range','total','injective','onto')};paths['adapter']=E/'native-c2-conjunction-adapter-certificate.json'
exports={'range':'canonicalC3Range21X17Y19ToOldInverseRange','total':'canonicalC3Total21X17ToOldInverseTotal','injective':'canonicalC3Injective21ToOldInverseInjective','onto':'canonicalC3Onto21Target19ToOldInverseOnto','adapter':'nativeConjunctionMapForC2'}
XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';WP='cbfbe4a088cc0a1b9f44805953fd80bfd9ab24bf8321e9ebe2c645d6b5682e44'
files={}
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==pin;files[p.relative_to(W).as_posix()]={'sha256':pin,'bytes':len(raw)};return json.loads(raw)
parents={k:load(paths[k],v)for k,v in pins.items()};X=load(H/'x0-full-definition-block-v1.json',XP);O=load(H/'native-c3-whole-witness-coordinate-certificate.json',WP)
def ops(c):
 tt=c['terms'];f=next(i for i,t in enumerate(tt)if t==['NUM',1])
 def imp(j):assert tt[j][0]=='I';return tt[j][1:]
 def both(j):a,z=imp(j);assert z==f;a,nb=imp(a);b,z=imp(nb);assert z==f;return a,b
 def ad(j,n):assert tt[j][0]=='Q'and tt[tt[j][1]]==['NUM',n];return imp(tt[j][2])
 return imp,both,ad
xi,xb,xa=ops(X);oi,ob,oa=ops(O)
j=X['roots']['X0Inverse_X17']
for n in(19,20,21,22):
 _,j=xa(j,n)
 if n in(20,22):
  for _ in range(4 if n==20 else 3):_,j=xi(j)
xbj,xout=xi(j);assert (xbj,xout)==(13761,14002)
root=next(s for s in O['templates']if s['name']=='c3_emptySourceHasTypedUInverseWitnessFixed');prem,_=oi(root['output']);_,obj=ob(prem);assert obj==33628
xf,xtail=xb(xbj);xr,xt=xb(xf);xinj,xonto=xb(xtail);of,otail=ob(obj);orr,ot=ob(of);oinj,oonto=ob(otail)
assert (xr,xt,xinj,xonto)==(13656,13752,13529,13606)and(orr,ot,oinj,oonto)==(33571,33594,33613,33622)
source_fields={'range':(xr,orr),'total':(xt,ot),'injective':(xinj,oinj),'onto':(xonto,oonto)}
# Load the unchanged strict Q218 native reader and pin every file used by its prefix.
reader=M/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP
base_reader=E/'review_native_implication_transport.py';assert hashlib.sha256(base_reader.read_bytes()).hexdigest()=='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
for p in(reader,base_reader,M/'native-r-only-library-q218.json',H/'q218-logical-delta-audit.json'):
 raw=p.read_bytes();assert len(raw)<3*2**20;files[p.relative_to(W).as_posix()]={'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
available={k:{s['name']:s for s in c['templates']}for k,c in parents.items()};replayed={};phase_times={}
for k in (('adapter',)if MODE=='--prepare'else tuple(parents)):
 tick=time.monotonic();d,sz,dp,ct=replay(parents[k]);assert not ct.get('CODE_ALIAS_R00',0);available[k]=d;replayed[k]={'templates':len(d),'new_export_rows':len(d[exports[k]]['proof'])};phase_times[k]=time.monotonic()-tick;assert time.monotonic()-START<LIMIT
terms=[];pool={}
def mk(k,*a):
 key=(k,*a)
 if key not in pool:assert len(terms)<50000 and time.monotonic()-START<LIMIT;pool[key]=len(terms);terms.append(list(key))
 return pool[key]
def im(c,j,bd=None):
 bd=bd or{}
 @lru_cache(None)
 def go(i):
  if i in bd:return bd[i]
  t=c['terms'][i];return mk(*t)if t[0]=='NUM'else mk(t[0],go(t[1]),go(t[2]))
 return go(j)
F=mk('NUM',1);I=lambda a,b:mk('I',a,b);AND=lambda a,b:I(I(a,I(b,F)),F)
fields={k:(im(X,a),im(O,b))for k,(a,b)in source_fields.items()}
canonical=im(X,xbj);old=im(O,obj)
cr,orr=fields['range'];ct,ot=fields['total'];ci,oi=fields['injective'];co,oo=fields['onto']
cf=AND(cr,ct);of=AND(orr,ot);cend=AND(ci,co);oend=AND(oi,oo)
assert canonical==AND(cf,cend)and old==AND(of,oend)
@lru_cache(None)
def fv(j):
 t=terms[j]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':return frozenset(terms[z][1]for z in t[1:])
 if t[0]=='I':return fv(t[1])|fv(t[2])
 assert t[0]=='Q';return fv(t[2])-{terms[t[1]][1]}
assert fv(canonical)==fv(old)=={1,17,19,21}
def callout(alias,name,args):
 assert alias in pins and name==exports[alias];s=available[alias][name];assert len(args)==len(s['parameters'])and not s['guards'];bd=dict(zip(s['parameters'],args))
 for a,b in s['disequalities']:
  a,b=terms[im(parents[alias],a,bd)],terms[im(parents[alias],b,bd)];assert a[0]==b[0]=='NUM'and a[1]!=b[1]
 out=im(parents[alias],s['output'],bd)
 if alias!='adapter':assert not args and out==I(*fields[alias])
 return out
rows=[]
def call(alias,args=()):
 out=callout(alias,exports[alias],list(args));rows.append({'rule':'CALL','parent':alias,'export':exports[alias],'args':list(args),'formula':out});return len(rows)-1
def mp(a,b):
 t=terms[rows[a]['formula']];assert t[0]=='I'and t[1]==rows[b]['formula'];rows.append({'rule':'MP','args':[a,b],'formula':t[2]});return len(rows)-1
r,t,ii,o=[call(k)for k in('range','total','injective','onto')]
f=mp(mp(call('adapter',(cr,orr,ct,ot)),r),t)
e=mp(mp(call('adapter',(ci,oi,co,oo)),ii),o)
out=mp(mp(call('adapter',(cf,of,cend,oend)),f),e);assert out==12 and rows[out]['formula']==I(canonical,old)
link={'format':'concrete-c3-canonical-bij-input-linked-native-v1','status_at_creation':'UNVERIFIED_FINAL_PENDING_REMOTE_FULL_NATIVE_REPLAY','parent_pins':pins,'parent_paths':{k:p.relative_to(W).as_posix()for k,p in paths.items()},'exports':exports,'terms':terms,'proof':rows,'endpoint':12,'output':I(canonical,old),'definitions':{'CanonicalC3Bij13761':canonical,'OldInverseBij33628':old,'CanonicalFun':cf,'OldFun':of,'CanonicalInjectiveOnto':cend,'OldInjectiveOnto':oend,'fields':{k:list(v)for k,v in fields.items()}},'full_x0_sha256':XP,'actual_witness_sha256':WP,'meaning':'Exact canonical Bij13761 to relocated inverse input Bij33628, preserving (Range AND Total) AND (Injective AND Onto). Four actual finite child proofs and one native conjunction adapter must all replay before final acceptance. This does not consume the inverse witness or close C3.'}
def check(c):
 assert c['parent_pins']==pins and c['parent_paths']==link['parent_paths']and c['exports']==exports and c['terms']==terms and c['definitions']==link['definitions']and c['full_x0_sha256']==XP and c['actual_witness_sha256']==WP
 done=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':f=callout(r['parent'],r['export'],r['args'])
  else:
   assert r['rule']=='MP';a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;t=terms[done[a]];assert t[0]=='I'and t[1]==done[b];f=t[2]
  assert f==r['formula'];done.append(f)
 assert len(done)==13 and c['endpoint']==12 and done[-1]==c['output']==I(canonical,old)
check(link)
if MODE=='--full':
 assert len(sys.argv)==3;CP=sys.argv[2];C=load(H/'native-c3-canonical-bij-input-linked-certificate.json',CP);assert set(replayed)==set(pins)
negative=[]
def bad(name,edit):
 c=copy.deepcopy(link);edit(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('accepted invalid link',name))
for k in('range','total','injective','onto'):
 bad('wrong child pin '+k,lambda c,k=k:c['parent_pins'].__setitem__(k,'0'*64))
 j=list(('range','total','injective','onto')).index(k)
 bad('receipt export '+k,lambda c,j=j:c['proof'][j].__setitem__('export','independent_review_pass'))
for n in(4,7,10):bad('reverse conjunction arrow '+str(n),lambda c,n=n:c['proof'][n]['args'].__setitem__(0,c['proof'][n]['args'][1]))
bad('self MP',lambda c:c['proof'][12]['args'].__setitem__(0,12))
bad('wrong sibling proof',lambda c:c['proof'][12]['args'].__setitem__(1,6))
bad('open hypothesis',lambda c:c['proof'][0].__setitem__('rule','HYP'))
bad('bare Bij target',lambda c:c.__setitem__('output',old))
bad('left associated structure',lambda c:c['definitions'].__setitem__('CanonicalC3Bij13761',cf))
bad('wrong frozen source',lambda c:c.__setitem__('full_x0_sha256','0'*64))
bad('wrong inverse source',lambda c:c.__setitem__('actual_witness_sha256','0'*64))
assert time.monotonic()-START<LIMIT
# Stored bytes include the deterministic unused terms interned by the negative controls.
# Compare only after the same controls have run; retain exact terms/rows/pins equality.
if MODE=='--full':check(C)
raw=(json.dumps(link,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20
if MODE=='--full':assert hashlib.sha256(raw).hexdigest()==CP
report={'utc':datetime.now(timezone.utc).isoformat(),'mode':MODE,'status':'FULL_FINITE_C3_BIJ_INPUT_REPLAY_PASS'if MODE=='--full'else'CONDITIONAL_SOURCE_AND_CONJUNCTION_ADAPTER_PASS_NOT_FULL_REPLAY','certificate_sha256':hashlib.sha256(raw).hexdigest(),'rows':13,'terms':len(terms),'bytes':len(raw),'actual_native_replayed':replayed,'phase_seconds':phase_times,'negative_controls':negative,'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Exact Bij input arrow only; no inverse witness/output/C3 closure.'}
if MODE=='--prepare':
 target=H/'native-c3-canonical-bij-input-linked-certificate.json';assert not target.exists();target.write_bytes(raw)
 files[target.relative_to(W).as_posix()]={'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}
 p=Path(__file__).resolve();r=p.read_bytes();files[p.relative_to(W).as_posix()]={'sha256':hashlib.sha256(r).hexdigest(),'bytes':len(r)}
 manifest={'format':'c3-bij-exact-remote-inputs-v1','files':files,'entrypoint':p.relative_to(W).as_posix(),'arguments':['--full',hashlib.sha256(raw).hexdigest()],'timeout_seconds':120,'external_memory_limit_bytes':4*2**30,'note':'Every file consumed by the finite-reader prefix and source/link checker is pinned. No receipt substitutes for proof. Full replay has not run in preparation mode.'}
 out=H/'native-c3-bij-remote-input-manifest.json';assert not out.exists();out.write_text(json.dumps(manifest,indent=2)+'\n')
 out=H/'native-c3-canonical-bij-input-linked-preparation.json'
else:out=H/'native-c3-canonical-bij-input-linked-full-check.json'
assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
