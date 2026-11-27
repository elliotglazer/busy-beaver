"""Independent exact Gamma5 covariant inner-domain review."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';QM=W/'lanes/q-machine/viable-alternative';START=time.monotonic()
p=H/'check-canonical-input-p-gamma5-witness-alpha-independent.py';SR='c562c3bd5388bc3f8d2372490b75d3fbc6269ed080b3832d76340f4b1687b786';assert hashlib.sha256(p.read_bytes()).hexdigest()==SR
text=p.read_text(encoding='utf-8-sig');marker="\nLP='5fdf";assert text.count(marker)==1;e={'__file__':str(p)};exec(compile(text.split(marker)[0],str(p),'exec'),e)
ts=e['ts'];mk=e['mk'];N=e['N'];I=e['I'];Q=e['Q'];F=e['F'];imp=e['imp'];it=e['it'];local=e['local'];load=e['load'];fv=e['fv'];D=e['Db'];both=e['both'];ex=e['ex'];AND=e['AND'];EX=e['EX']
A=e['B'];ultimate=e['ultimate'];d1,b=both(ex(A,30));d2,inner=both(ex(b,31));e1,c=both(ex(ultimate,30));e2,last=both(ex(c,31))
assert(d1,d2,e1,e2)==(D(30,36),D(31,37),D(30,31),D(31,32))
B=EX(30,AND(e1,EX(31,AND(e2,inner))));assert B!=ultimate and inner!=last and fv(A)==fv(B)=={1,26,28,29}
SOURCE='5fdfdab1b4569e5c8856dd9978a8efc1afa081cf8a727f28cc39306f5c6fb541';source=load(E/'native-canonical-u-input-p-gamma5-witness-alpha-certificate.json',SOURCE)
assert A==it(source,source['definitions']['OutputWitnessAligned'])and ultimate==it(source,source['definitions']['UltimateInnerTarget'])
expected={'InputWitnessAlignedGamma5':A,'OutputInnerDomainsAlignedGamma5':B,'UltimateInnerTarget':ultimate,'OldWitnessDomain30':d1,'OldSupportDomain31':d2,'TargetWitnessDomain30':e1,'TargetSupportDomain31':e2,'CanonicalWellFilterRetained':inner,'UltimateWellFilterUnproved':last}
PINS={'domain':'c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089','ops':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}
parents={'domain':load(QM/'native-domain-probe-schema-certificate.json',PINS['domain']),'ops':load(K/'native-neighborhood-probe-change-certificate.json',PINS['ops'])}
LP='0a8a8092e79c9e514aba4be2db2b16a768ccac109b3105553a27976b3cacce31';C=load(E/'native-canonical-u-input-p-gamma5-inner-domain-prefix-certificate.json',LP)
p=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(p.read_bytes()).hexdigest()==RP;body=[]
for st in ast.parse(p.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(p)};exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay'];done={};stats={};guard_instances=[]
for key,c in parents.items():
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 d,sz,dp,ct=replay(c);assert not ct.get('CODE_ALIAS_R00',0);done[key]=d;stats[key]={'pin':PINS[key],'templates':len(d)}
def call(alias,name,args,record=False):
 s=done[alias][name];assert not s['guards']and len(args)==len(s['parameters']);bd=tuple(zip(s['parameters'],args));guards=[]
 for a,b in s['disequalities']:
  a,b=ts[it(parents[alias],a,bd)],ts[it(parents[alias],b,bd)];assert a[0]==b[0]=='NUM'and a[1]!=b[1];guards.append([a[1],b[1]])
 if record and alias=='domain':guard_instances.append({'export':name,'args':[ts[j][1]for j in args],'guards':guards})
 return it(parents[alias],s['output'],bd)
allowed={('ops',s)for s in('composition','distribution','k','nativeS')}|{('domain','domainFreshToProbe2'),('domain','domainProbe2ToFresh')}
def check(c,record=False):
 assert time.monotonic()-START<25
 assert c['format']=='exact-canonical-input-p-gamma5-inner-domain-prefix-v1'and c['parent_pins']==PINS and c['source_witness_alpha_pin']==SOURCE
 cm=local(c);assert {k:cm[j]for k,j in c['definitions'].items()}==expected
 out=[];gens=[];dcalls=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   assert(r['parent'],r['export'])in allowed;args=tuple(cm[a]for a in r['args']);f=call(r['parent'],r['export'],args,record)
   if r['parent']=='domain':dcalls.append((j,r['export'],args))
  elif r['rule']=='MP':
   p,q=r['args'];assert type(p)is type(q)is int and 0<=p<j and 0<=q<j;a,f=imp(out[p]);assert a==out[q]
  else:
   assert r['rule']=='GEN';z,p=r['args'];assert type(p)is int and 0<=p<j and ts[cm[z]][0]=='NUM';f=mk('Q',cm[z],out[p]);gens.append((j,ts[cm[z]][1]))
  assert f==cm[r['formula']];out.append(f)
 assert len(out)==43 and c['endpoint']==42 and cm[c['output']]==out[-1]==I(A,B)
 assert gens==[(16,31),(38,30)]and out[4]==I(d1,e1)and out[9]==I(d2,e2)
 assert dcalls==[(0,'domainFreshToProbe2',(N(30),N(36))),(1,'domainProbe2ToFresh',(N(30),N(31))),(5,'domainFreshToProbe2',(N(31),N(37))),(6,'domainProbe2ToFresh',(N(31),N(32)))]
 oldSupport=EX(31,AND(d2,inner));newSupport=EX(31,AND(e2,inner))
 assert out[13]==I(AND(d2,inner),AND(e2,inner))and out[20]==I(oldSupport,newSupport)
 assert out[24]==I(AND(d1,oldSupport),AND(e1,oldSupport))and out[32]==I(AND(e1,oldSupport),AND(e1,newSupport))
 assert out[35]==I(AND(d1,oldSupport),AND(e1,newSupport))
 return out
out=check(C,True);negative=[]
def put(c,j):
 tt=c['terms'];ix={tuple(t):k for k,t in enumerate(tt)}
 @lru_cache(None)
 def go(v):
  t=ts[v];z=t if t[0]=='NUM'else(t[0],go(t[1]),go(t[2]))
  if z not in ix:ix[z]=len(tt);tt.append(list(z))
  return ix[z]
 return go(j)
def reject(name,edit):
 bad=copy.deepcopy(C);edit(bad)
 try:check(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('accepted malformed link',name))
for j,row in((0,30),(6,31)):reject('forbidden domain probe at '+str(j),lambda c,j=j,row=row:c['proof'][j]['args'].__setitem__(1,put(c,N(row))))
for j,k in((0,31),(5,32)):reject('wrong domain variance '+str(j),lambda c,j=j,k=k:c['proof'][j]['args'].__setitem__(1,put(c,N(k))))
for j in(16,38):
 reject('wrong GEN '+str(j),lambda c,j=j:c['proof'][j]['args'].__setitem__(0,put(c,N(26))))
 reject('open GEN '+str(j),lambda c,j=j:c['proof'][j]['args'].__setitem__(1,j))
reject('self MP',lambda c:c['proof'][3]['args'].__setitem__(0,3))
reject('receipt import',lambda c:c['proof'][0].__setitem__('export','review_PASS'))
reject('unpaid substitution rule',lambda c:c['proof'][0].__setitem__('rule','SUBST'))
reject('wrong parent pin',lambda c:c['parent_pins'].__setitem__('domain','0'*64))
reject('wrong source pin',lambda c:c.__setitem__('source_witness_alpha_pin','0'*64))
reject('different inner body',lambda c:c['definitions'].__setitem__('CanonicalWellFilterRetained',put(c,last)))
for name,f in [('ultimate overclaim',I(A,ultimate)),('reversed arrow',I(B,A)),('unconditional target',B),('first domain omitted',I(A,EX(30,EX(31,AND(e2,inner))))),('second domain omitted',I(A,EX(30,AND(e1,EX(31,inner)))))]:reject(name,lambda c,f=f:c.__setitem__('output',put(c,f)))
assert len(negative)==19 and len(guard_instances)==4 and time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_CANONICAL_GAMMA5_INNER_DOMAIN_PREFIX_PASS','certificate_sha256':LP,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_reader_sha256':SR,'native_parents':stats,'domain_arrows':[[30,36,31],[31,37,32]],'actual_call_guards':guard_instances,'closed_GENs':[[16,31],[38,30]],'linked_rows':43,'free':[1,26,28,29],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact two covariant domain changes retaining selected Ex30/Ex31 and canonical Well/filter. No composition with witness alpha or ultimateGamma5/fullP/U claim.'}
raw=(json.dumps(report,indent=2)+'\n').encode();(H/'canonical-input-p-gamma5-inner-domain-prefix-independent-check.json').write_bytes(raw);print(raw.decode())
