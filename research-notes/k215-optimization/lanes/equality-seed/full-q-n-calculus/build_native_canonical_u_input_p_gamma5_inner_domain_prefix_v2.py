"""Four exact domain arrows after canonical U outer-binder alignment."""
from pathlib import Path
from functools import lru_cache
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';QM=W/'lanes/q-machine/viable-alternative';start=time.monotonic()
PINS={'domain':'c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089','ops':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}
PATHS={'domain':QM/'native-domain-probe-schema-certificate.json','ops':K/'native-neighborhood-probe-change-certificate.json'}
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
parents={k:load(PATHS[k],pin)for k,pin in PINS.items()}
p=M/'check-native-library-q218.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';rb=[]
for st in ast.parse(p.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 rb.append(st)
env={'__file__':str(p)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay'];native=[]
for key,c in parents.items():
 done,sz,dp,ct=replay(c);assert not ct.get('CODE_ALIAS_R00',0);native.append({'parent':key,'pin':PINS[key],'templates':len(done)})
terms=[];ix={}
def mk(*t):
 if t not in ix:assert len(terms)<50000;ix[t]=len(terms);terms.append(list(t))
 return ix[t]
def it(c,j,args=()):
 params=dict(args)
 @lru_cache(None)
 def go(i):
  if i in params:return params[i]
  t=c['terms'][i];return mk(*t)if t[0]in('NUM','VAR')else mk(t[0],go(t[1]),go(t[2]))
 return go(j)
N=lambda n:mk('NUM',n);I=lambda a,b:mk('I',a,b);Q=lambda z,a:mk('Q',N(z),a);R=lambda a,b:mk('R',N(a),N(b));F=N(1)
def imp(j):assert terms[j][0]=='I';return terms[j][1:]
def both(j):a,f=imp(j);assert f==F;a,nb=imp(a);b,f=imp(nb);assert f==F;return a,b
def allD(j,z):t=terms[j];assert t[0]=='Q'and terms[t[1]]==['NUM',z];return imp(t[2])
def exD(j,z):q,f=imp(j);assert f==F;t=terms[q];assert t[0]=='Q'and terms[t[1]]==['NUM',z];b,f=imp(t[2]);assert f==F;return both(b)
def fields(j):
 d29,j=allD(j,29);d30,j=allD(j,30);ws,j=imp(j);ps,j=imp(j);d31,j=exD(j,31);d32,j=exD(j,32);wt,j=both(j);pt,union=both(j);return [d29,d30,ws,ps,d31,d32,wt,pt,union]

SOURCE='5fdfdab1b4569e5c8856dd9978a8efc1afa081cf8a727f28cc39306f5c6fb541';sp=load(H/'native-canonical-u-input-p-gamma5-witness-alpha-certificate.json',SOURCE)
A=it(sp,sp['definitions']['OutputWitnessAligned']);ULTIMATE=it(sp,sp['definitions']['UltimateInnerTarget'])
d1,b=exD(A,30);d2,inner=exD(b,31);e1,c=exD(ULTIMATE,30);e2,last=exD(c,31)
D=lambda row,k:Q(k,I(R(1,k),R(row,k)));NEG=lambda a:I(a,F);AND=lambda a,b:NEG(I(a,NEG(b)));EX=lambda z,a:NEG(Q(z,NEG(a)))
assert(d1,d2,e1,e2)==(D(30,36),D(31,37),D(30,31),D(31,32))
B=EX(30,AND(e1,EX(31,AND(e2,inner))));assert B!=ULTIMATE and inner!=last
D_EFS={'InputWitnessAlignedGamma5':A,'OutputInnerDomainsAlignedGamma5':B,'UltimateInnerTarget':ULTIMATE,'OldWitnessDomain30':d1,'OldSupportDomain31':d2,'TargetWitnessDomain30':e1,'TargetSupportDomain31':e2,'CanonicalWellFilterRetained':inner,'UltimateWellFilterUnproved':last}
def callformula(parent,name,args):
 c=parents[parent];s=next(s for s in c['templates']if s['name']==name);assert len(args)==len(s['parameters']);mapping=tuple(zip(s['parameters'],args));assert not s['guards']
 for a,b in s['disequalities']:
  aa=it(c,a,mapping);bb=it(c,b,mapping);assert terms[aa][0]==terms[bb][0]=='NUM'and terms[aa][1]!=terms[bb][1]
 return it(c,s['output'],mapping)
rows=[]
def add(rule,args,f,**kw):rows.append({'rule':rule,'args':list(args),'formula':f,**kw});return len(rows)-1
def call(parent,name,args):return add('CALL',args,callformula(parent,name,tuple(args)),parent=parent,export=name)
def mp(p,q):a,b=imp(rows[p]['formula']);assert a==rows[q]['formula'];return add('MP',(p,q),b)
def compose(p,q):a,b=imp(rows[p]['formula']);bb,c=imp(rows[q]['formula']);assert b==bb;return mp(mp(call('ops','composition',(a,b,c)),p),q)
def lift(z,p):a,b=imp(rows[p]['formula']);g=add('GEN',(N(z),p),Q(z,rows[p]['formula']));return mp(call('ops','distribution',(a,b,N(z))),g)
def under(d,p):a,b=imp(rows[p]['formula']);k=mp(call('ops','k',(I(a,b),d)),p);return mp(call('ops','nativeS',(d,a,b)),k)
def domain(row,pfrom,pto):
 p=call('domain','domainFreshToProbe2',(N(row),N(pfrom)));q=call('domain','domainProbe2ToFresh',(N(row),N(pto)));return compose(p,q)
def contrap(p):
 a,b=imp(rows[p]['formula']);return mp(call('ops','composition',(a,b,F)),p)
def left_and(p,right):
 a,b=imp(rows[p]['formula']);return contrap(mp(call('ops','composition',(a,b,NEG(right))),p))
def right_and(left,p):return contrap(under(left,contrap(p)))
def exlift(z,p):return contrap(lift(z,contrap(p)))
p1=domain(30,36,31);p2=domain(31,37,32)
assert rows[p1]['formula']==I(d1,e1)and rows[p2]['formula']==I(d2,e2)
supportArrow=exlift(31,left_and(p2,inner))
oldSupport=EX(31,AND(d2,inner));newSupport=EX(31,AND(e2,inner));assert rows[supportArrow]['formula']==I(oldSupport,newSupport)
leftArrow=left_and(p1,oldSupport);rightArrow=right_and(e1,supportArrow)
wholeArrow=exlift(30,compose(leftArrow,rightArrow));assert rows[wholeArrow]['formula']==I(A,B)
cert={'format':'exact-canonical-input-p-gamma5-inner-domain-prefix-v1','parent_pins':PINS,'source_witness_alpha_pin':SOURCE,'terms':terms,'definitions':D_EFS,'proof':rows,'endpoint':wholeArrow,'output':I(A,B),'meaning':'Two actual covariant domain-schema arrows lifted through the exact Gamma5 typed output existential prefix. Both same witnesses and the entire canonical Well/filter conjunction are retained; ultimate inner target is separate.'}
def check(c):
 assert c['parent_pins']==PINS and c['source_witness_alpha_pin']==SOURCE and c['terms']==terms and c['definitions']==D_EFS;done=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   assert(r['parent'],r['export'])in{('ops',n)for n in('composition','distribution','k','nativeS')}|{('domain','domainFreshToProbe2'),('domain','domainProbe2ToFresh')};f=callformula(r['parent'],r['export'],tuple(r['args']))
  elif r['rule']=='MP':
   p,q=r['args'];assert type(p)is type(q)is int and 0<=p<j and 0<=q<j;a,f=imp(done[p]);assert a==done[q]
  else:
   assert r['rule']=='GEN';z,p=r['args'];assert type(p)is int and 0<=p<j and terms[z][0]=='NUM';f=mk('Q',z,done[p])
  assert f==r['formula'];done.append(f)
 assert len(done)==43 and c['endpoint']==42 and c['output']==done[42]==I(A,B)
check(cert);negative=[]
for mode in('wrong_parent','source_pin','source_definition','target_overclaim','reverse_arrow','future_MP','open_GEN','wrong_GEN','new_rule','receipt_import','bad_domain_guard','first_domain_variance','second_domain_variance','drop_witness_domain'):
 bad=copy.deepcopy(cert)
 if mode=='wrong_parent':bad['parent_pins']['domain']='0'*64
 elif mode=='source_pin':bad['source_witness_alpha_pin']='0'*64
 elif mode=='source_definition':bad['definitions']['InputWitnessAlignedGamma5']=B
 elif mode=='target_overclaim':bad['output']=I(A,ULTIMATE)
 elif mode=='reverse_arrow':bad['output']=I(B,A)
 elif mode=='future_MP':
  j=next(j for j,r in enumerate(bad['proof'])if r['rule']=='MP');bad['proof'][j]['args'][0]=j
 elif mode=='open_GEN':
  j=next(j for j,r in enumerate(bad['proof'])if r['rule']=='GEN');bad['proof'][j]['args'][1]=j
 elif mode=='wrong_GEN':next(r for r in bad['proof']if r['rule']=='GEN')['args'][0]=N(32)
 elif mode=='new_rule':bad['proof'][0]['rule']='SUBST'
 elif mode=='receipt_import':bad['proof'][0]['export']='review_PASS'
 elif mode=='bad_domain_guard':bad['proof'][0]['args'][1]=N(30)
 elif mode=='first_domain_variance':bad['proof'][0]['args'][1]=N(31)
 elif mode=='second_domain_variance':bad['proof'][5]['args'][1]=N(32)
 else:bad['output']=I(A,EX(30,EX(31,AND(e2,inner))))
 try:check(bad)
 except(AssertionError,KeyError,IndexError,StopIteration):negative.append(mode)
 else:raise AssertionError(mode)
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(terms)<50000 and time.monotonic()-start<25
with(H/'native-canonical-u-input-p-gamma5-inner-domain-prefix-certificate.json').open('xb')as f:f.write(raw)
report={'status':'FINITE_NATIVE_DOMAIN_PREFIX_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'native_parents':native,'linked_rows':len(rows),'closed_GEN_labels':[31,30],'domain_arrows':[[30,36,31],[31,37,32]],'negative_controls':negative,'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Exact Gamma5 typed existential domain prefix only; canonical Well/filter retained, ultimate inner target unproved.'}
with(H/'canonical-u-input-p-gamma5-inner-domain-prefix-generation.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
