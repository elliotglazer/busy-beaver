"""Independent source/variance audit of four canonical-U domain arrows."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';QM=W/'lanes/q-machine/viable-alternative';START=time.monotonic()
p=H/'check-canonical-u-existsupport4097-to32-independent.py';SR='0754a2aeb18f4c0d0977fc0446ec4c36ff67878b36d609fc84b11be5d53efdc2';assert hashlib.sha256(p.read_bytes()).hexdigest()==SR
text=p.read_text(encoding='utf-8-sig');assert text.count('\nPINS=')==1;e={'__file__':str(p)};exec(compile(text.split('\nPINS=')[0],str(p),'exec'),e)
ts=e['ts'];mk=e['mk'];N=e['N'];I=e['I'];Q=e['Q'];F=e['F'];imp=e['imp'];both=e['both'];ad=e['ad'];ex=e['ex'];fv=e['fv'];it=e['it'];local=e['local'];load=e['load'];oldU=e['W1'];g=e
while 'X'not in g:g=g['e']
X=g['X'];XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
j=it(X,X['roots']['X0Composition_X17'])
for z in(19,20,21,22,23,24,25,26):
 _,j=ad(j,z)
 if z in(20,22):
  for _ in range(4):_,j=imp(j)
 elif z in(24,26):
  for _ in range(3):_,j=imp(j)
_,j=imp(j);_,j=both(ex(j,27));_,j=both(ex(j,28));_,j=both(j);_,j=both(j);newU,_=both(j);assert newU==it(X,9325)
def fields(j):
 d29,j=ad(j,29);d30,j=ad(j,30);ws,j=imp(j);ps,j=imp(j);d31,j=both(ex(j,31));d32,j=both(ex(j,32));wt,j=both(j);pt,un=both(j);return[d29,d30,ws,ps,d31,d32,wt,pt,un]
old,new=fields(oldU),fields(newU);assert new==[it(X,j)for j in(723,728,3209,8084,1006,1011,4246,9292,9301)]
SOURCE='ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7';src=load(E/'native-canonical-u-existsupport4097-to32-linked-certificate.json',SOURCE);assert oldU==it(src,src['definitions']['OutputWholeU'])
D=lambda r,k:Q(k,I(mk('R',N(1),N(k)),mk('R',N(r),N(k))))
SPECS=[('input_row29',29,30,25,new[0],old[0]),('input_support30',30,31,26,new[1],old[1]),('output_row31',31,27,32,old[4],new[4]),('output_support32',32,28,33,old[5],new[5])]
for name,r,k,kk,a,c in SPECS:assert a==D(r,k)and c==D(r,kk)and fv(a)==fv(c)=={1,r}
PINS={'domain':'c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089','ops':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}
parents={'domain':load(QM/'native-domain-probe-schema-certificate.json',PINS['domain']),'ops':load(K/'native-neighborhood-probe-change-certificate.json',PINS['ops'])}
LP='d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148';C=load(E/'native-canonical-u-four-domain-arrows-certificate.json',LP)
p=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(p.read_bytes()).hexdigest()==RP;body=[]
for st in ast.parse(p.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(p)};exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay'];done={};stats={};guard_instances=[]
for key,c in parents.items():
 assert time.monotonic()-START<25 and c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd';d,sz,dp,cnt=replay(c);assert not cnt.get('CODE_ALIAS_R00',0);done[key]=d;stats[key]={'pin':PINS[key],'templates':len(d)}
def call(alias,name,args,record=False):
 s=done[alias][name];assert len(args)==len(s['parameters'])and not s['guards'];bd=tuple(zip(s['parameters'],args));guards=[]
 for a,b in s['disequalities']:
  a,b=ts[it(parents[alias],a,bd)],ts[it(parents[alias],b,bd)];assert a[0]==b[0]=='NUM'and a[1]!=b[1];guards.append([a[1],b[1]])
 if record and alias=='domain':guard_instances.append({'export':name,'args':[ts[j][1]for j in args],'disequalities':guards})
 return it(parents[alias],s['output'],bd)
def check(c,record=False):
 assert c['format']=='exact-canonical-u-four-domain-arrows-v1'and c['parent_pins']==PINS and c['source_U_pin']==SOURCE and c['canonical_X0_pin']==XP
 cm=local(c);dd=c['definitions'];assert set(dd)=={'AlignedIntermediateU','CanonicalC1U9325','old_fields','canonical_fields'}
 assert cm[dd['AlignedIntermediateU']]==oldU and cm[dd['CanonicalC1U9325']]==newU and [cm[v]for v in dd['old_fields']]==old and [cm[v]for v in dd['canonical_fields']]==new
 assert len(c['proofs'])==4
 for item,spec in zip(c['proofs'],SPECS):
  name,row,k,kk,a,b=spec;assert(item['name'],item['row'],item['probe_from'],item['probe_to'])==(name,row,k,kk);out=[];calls=[]
  for j,r in enumerate(item['proof']):
   if r['rule']=='CALL':
    assert(r['parent'],r['export'])in{('ops','composition'),('domain','domainFreshToProbe2'),('domain','domainProbe2ToFresh')};args=tuple(cm[v]for v in r['args']);f=call(r['parent'],r['export'],args,record);calls.append((r['parent'],r['export'],args))
   else:
    assert r['rule']=='MP';p,q=r['args'];assert type(p)is type(q)is int and 0<=p<j and 0<=q<j;ant,f=imp(out[p]);assert ant==out[q]
   assert f==cm[r['formula']];out.append(f)
  assert len(out)==5 and item['endpoint']==4 and cm[item['output']]==out[-1]==I(a,b)
  assert calls==[('ops','composition',(a,D(row,2),b)),('domain','domainFreshToProbe2',(N(row),N(k))),('domain','domainProbe2ToFresh',(N(row),N(kk)))]
check(C,True)
negative=[]
def put(c,j):
 tt=c['terms'];idx={tuple(t):k for k,t in enumerate(tt)}
 @lru_cache(None)
 def go(v):
  t=ts[v];z=t if t[0]=='NUM'else(t[0],go(t[1]),go(t[2]))
  if z not in idx:idx[z]=len(tt);tt.append(list(z))
  return idx[z]
 return go(j)
def reject(name,edit):
 c=copy.deepcopy(C);edit(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('accepted malformed packet',name))
for n,spec in enumerate(SPECS):
 reject('reversed arrow '+str(n),lambda c,n=n,spec=spec:c['proofs'][n].__setitem__('output',put(c,I(spec[-1],spec[-2]))))
 reject('wrong canonical probe '+str(n),lambda c,n=n:c['proofs'][n]['proof'][3]['args'].__setitem__(1,put(c,N(99))))
reject('missing arrow',lambda c:c['proofs'].pop())
reject('forged parent pin',lambda c:c['parent_pins'].__setitem__('domain','0'*64))
reject('receipt import',lambda c:c['proofs'][0]['proof'][1].__setitem__('export','review_pass'))
reject('unproved alpha rule',lambda c:c['proofs'][0]['proof'][1].__setitem__('rule','ALPHA'))
reject('self MP',lambda c:c['proofs'][0]['proof'][2]['args'].__setitem__(0,2))
reject('wrong middle formula',lambda c:c['proofs'][0]['proof'][0]['args'].__setitem__(1,put(c,F)))
reject('swapped source field',lambda c:c['definitions']['old_fields'].__setitem__(0,c['definitions']['old_fields'][1]))
reject('swapped target field',lambda c:c['definitions']['canonical_fields'].__setitem__(4,c['definitions']['canonical_fields'][5]))
allowed_boundary=[]
for name in('domainFreshToProbe2','domainProbe2ToFresh'):
 for row,k in((1,25),(2,25),(29,1),(29,2),(29,29)):
  try:call('domain',name,(N(row),N(k)))
  except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name+':invalid '+str((row,k)))
  else:allowed_boundary.append([name,row,k])
assert allowed_boundary==[['domainFreshToProbe2',1,25],['domainProbe2ToFresh',1,25]]
assert len(guard_instances)==8 and time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_FOUR_CANONICAL_U_DOMAIN_ARROWS_PASS','certificate_sha256':LP,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_reader_sha256':SR,'native_parents':stats,'source_pin':SOURCE,'target_pin':XP,'directions':[{'name':n,'row':r,'from_probe':k,'to_probe':kk}for n,r,k,kk,a,b in SPECS],'native_call_guard_instances':guard_instances,'allowed_row1_boundary':allowed_boundary,'proof_rows':20,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Four closed domain implications only, with exact source/target field identity and actual finite proof replay. Other Well/P/Union fields and whole C1 U remain open.'}
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576;(H/'canonical-u-four-domain-arrows-independent-check.json').write_bytes(raw);print(raw.decode())

