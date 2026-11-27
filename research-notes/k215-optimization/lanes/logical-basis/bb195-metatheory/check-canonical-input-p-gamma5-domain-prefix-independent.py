"""Independent exact Gamma5 contravariant-domain prefix review."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';QM=W/'lanes/q-machine/viable-alternative';START=time.monotonic()
p=H/'check-canonical-input-p-gamma5-outer-independent.py';SR='f937556910301091ac52587ad0f4277500d41bb122d333dadf643a6605803102';assert hashlib.sha256(p.read_bytes()).hexdigest()==SR
text=p.read_text(encoding='utf-8-sig');marker="\nLP='1fdd";assert text.count(marker)==1;e={'__file__':str(p)};exec(compile(text.split(marker)[0],str(p),'exec'),e)
ts=e['ts'];mk=e['mk'];N=e['N'];I=e['I'];Q=e['Q'];F=e['F'];imp=e['imp'];ad=e['ad'];it=e['it'];local=e['local'];load=e['load'];fv=e['fv'];D=e['Db']
A=e['B'];ultimate=e['ultimate'];d1,b=ad(A,28);d2,inner=ad(b,29);e1,b=ad(ultimate,28);e2,last=ad(b,29)
assert(d1,d2,e1,e2)==(D(28,34),D(29,35),D(28,29),D(29,30))
B=Q(28,I(e1,Q(29,I(e2,inner))));assert B!=ultimate and inner!=last and fv(A)==fv(B)=={1,26}
SOURCE='1fdd656f6f6652ab7b0b51e270acfbb82ea42ff20d33d602ad87ceb3cf00d738';source=load(E/'native-canonical-u-input-p-gamma5-outer-certificate.json',SOURCE)
assert A==it(source,source['definitions']['OuterAlignedGamma5'])and ultimate==it(source,source['definitions']['UltimateIntermediateGamma5'])
expected={'InputOuterAlignedGamma5':A,'OutputDomainAlignedGamma5':B,'UltimateIntermediateGamma5':ultimate,'OldParameterDomain28':d1,'OldParameterDomain29':d2,'TargetParameterDomain28':e1,'TargetParameterDomain29':e2,'CanonicalInnerBodyRetained':inner,'UltimateInnerBodyUnproved':last}
PINS={'domain':'c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089','ops':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}
parents={'domain':load(QM/'native-domain-probe-schema-certificate.json',PINS['domain']),'ops':load(K/'native-neighborhood-probe-change-certificate.json',PINS['ops'])}
LP='08051c118e36fbc17f6e3ee7b29eb5b66e5817fb7aeed7953e1b5bdabe274a57';C=load(E/'native-canonical-u-input-p-gamma5-domain-prefix-certificate.json',LP)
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
 assert c['format']=='exact-canonical-input-p-gamma5-parameter-domain-prefix-v1'and c['parent_pins']==PINS and c['source_outer_alpha_pin']==SOURCE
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
 assert len(out)==27 and c['endpoint']==26 and cm[c['output']]==out[-1]==I(A,B)
 assert gens==[(12,29),(24,28)]and out[4]==I(e1,d1)and out[9]==I(e2,d2)
 assert dcalls==[(0,'domainFreshToProbe2',(N(28),N(29))),(1,'domainProbe2ToFresh',(N(28),N(34))),(5,'domainFreshToProbe2',(N(29),N(30))),(6,'domainProbe2ToFresh',(N(29),N(35)))]
 assert out[11]==I(I(d2,inner),I(e2,inner))and out[14]==I(Q(29,I(d2,inner)),Q(29,I(e2,inner)))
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
for j,row in((0,28),(1,28),(5,29),(6,29)):reject('forbidden domain probe at '+str(j),lambda c,j=j,row=row:c['proof'][j]['args'].__setitem__(1,put(c,N(row))))
for j,k in((0,34),(5,35)):reject('reversed domain variance '+str(j),lambda c,j=j,k=k:c['proof'][j]['args'].__setitem__(1,put(c,N(k))))
for j in(12,24):
 reject('wrong GEN '+str(j),lambda c,j=j:c['proof'][j]['args'].__setitem__(0,put(c,N(26))))
 reject('open GEN '+str(j),lambda c,j=j:c['proof'][j]['args'].__setitem__(1,j))
reject('self MP',lambda c:c['proof'][3]['args'].__setitem__(0,3))
reject('receipt import',lambda c:c['proof'][0].__setitem__('export','review_PASS'))
reject('unpaid substitution rule',lambda c:c['proof'][0].__setitem__('rule','SUBST'))
reject('wrong parent pin',lambda c:c['parent_pins'].__setitem__('domain','0'*64))
reject('wrong source pin',lambda c:c.__setitem__('source_outer_alpha_pin','0'*64))
reject('different inner body',lambda c:c['definitions'].__setitem__('CanonicalInnerBodyRetained',put(c,last)))
for name,f in [('ultimate overclaim',I(A,ultimate)),('reversed arrow',I(B,A)),('unconditional target',B),('first domain omitted',I(A,Q(28,Q(29,I(e2,inner))))),('second domain omitted',I(A,Q(28,I(e1,Q(29,inner)))) )]:reject(name,lambda c,f=f:c.__setitem__('output',put(c,f)))
assert len(negative)==21 and len(guard_instances)==4 and time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_CANONICAL_GAMMA5_DOMAIN_PREFIX_PASS','certificate_sha256':LP,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_reader_sha256':SR,'native_parents':stats,'domain_arrows':[[28,29,34],[29,30,35]],'actual_call_guards':guard_instances,'closed_GENs':[[12,29],[24,28]],'linked_rows':27,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact two contravariant domain changes with canonical inner body unchanged. No composition with prior alpha theorem or ultimateGamma5/fullP/U claim.'}
raw=(json.dumps(report,indent=2)+'\n').encode();(H/'canonical-input-p-gamma5-domain-prefix-independent-check.json').write_bytes(raw);print(raw.decode())
