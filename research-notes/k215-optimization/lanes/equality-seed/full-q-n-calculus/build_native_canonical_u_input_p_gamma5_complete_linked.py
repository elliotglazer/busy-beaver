"""One concrete complete canonical-inputP Gamma5 linked native consumer."""
from pathlib import Path
from functools import lru_cache
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';K=W/'lanes/k-schema/viable-alternative';QM=W/'lanes/q-machine/viable-alternative';START=time.monotonic()
PINS={'outer':'1fdd656f6f6652ab7b0b51e270acfbb82ea42ff20d33d602ad87ceb3cf00d738','parameter_domains':'08051c118e36fbc17f6e3ee7b29eb5b66e5817fb7aeed7953e1b5bdabe274a57','witness':'5fdfdab1b4569e5c8856dd9978a8efc1afa081cf8a727f28cc39306f5c6fb541','inner_domains':'0a8a8092e79c9e514aba4be2db2b16a768ccac109b3105553a27976b3cacce31','well':'efc3fc85bab02ec7bebf994323d16122f2e8fc50ac7f418cedf74dff7b7daeca','filter':'bc1a15dfef7872e3eca0e87807df1875917a47d1d1e00988ef31cf876ad2f752','domain':'c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089','ops':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}
STEMS={'outer':'outer','parameter_domains':'domain-prefix','witness':'witness-alpha','inner_domains':'inner-domain-prefix','well':'well','filter':'filter'}
FILES={k:H/('native-canonical-u-input-p-gamma5-'+v+'-certificate.json')for k,v in STEMS.items()};FILES.update(domain=QM/'native-domain-probe-schema-certificate.json',ops=K/'native-neighborhood-probe-change-certificate.json')
REVS={'outer':(M/'canonical-input-p-gamma5-outer-independent-review.txt','22d10da2eaed8e25e34a0cb10c5b5c49c07ca52bdd0ca51df634eac1002cb287'),'parameter_domains':(M/'canonical-input-p-gamma5-domain-prefix-independent-review.txt','267c7fb402150c5f19ffe355f08f622b2136430fc18e8415d061193e14c7daaf'),'witness':(M/'canonical-input-p-gamma5-witness-alpha-independent-review.txt','98821649aff251dc27bef0b7a72cf3c6255c1dcdf7b0bcc175bc2cf9d917def9'),'inner_domains':(M/'canonical-input-p-gamma5-inner-domain-prefix-independent-review.txt','5467715aa4020cdea9b3a2a1e2da9802440c518b454934ca7ffc91e441d9d2d1'),'well':(M/'canonical-input-p-gamma5-well-independent-review.txt','bcd8bc3135e843b95ef29ccfa29d7d9d33dd58466fb684a5ef658d02c4ccd68d'),'filter':(K/'canonical-u-input-p-gamma5-filter-independent-review.txt','69411ed46b140248fb6057b0e367d926362ee67afe5d459e407fd4efe4ab98cf')}
for k,(p,pin)in REVS.items():assert hashlib.sha256(p.read_bytes()).hexdigest()==pin and 'PASS'in p.read_text()

def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==pin
 d=json.loads(raw);assert len(d['terms'])<=50000;return d
P={k:load(FILES[k],pin)for k,pin in PINS.items()}
assert len(P['filter']['terms'])==34235
UP='ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';DP='d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148'
u=load(H/'native-canonical-u-existsupport4097-to32-linked-certificate.json',UP);x=load(K/'x0-full-definition-block-v1.json',XP);d=load(H/'native-canonical-u-four-domain-arrows-certificate.json',DP)
t=[];ix={}
def mk(*a):
 if a not in ix:assert len(t)<50000;ix[a]=len(t);t.append(a)
 return ix[a]
def importer(c):
 @lru_cache(None)
 def go(j):
  a=c['terms'][j];return mk(*a)if a[0]in('NUM','VAR')else mk(a[0],go(a[1]),go(a[2]))
 return go
N=lambda n:mk('NUM',n);I=lambda a,b:mk('I',a,b);Q=lambda z,a:mk('Q',N(z),a);R=lambda a,b:mk('R',N(a),N(b));F=N(1)
NEG=lambda a:I(a,F);AND=lambda a,b:NEG(I(a,NEG(b)));EX=lambda z,a:NEG(Q(z,NEG(a)))
D=lambda r,k:Q(k,I(R(1,k),R(r,k)))
def imp(j):assert t[j][0]=='I';return t[j][1:]
def both(j):a,f=imp(j);assert f==F;a,nb=imp(a);b,f=imp(nb);assert f==F;return a,b
def allD(j,z):a=t[j];assert a[0]=='Q'and t[a[1]]==('NUM',z);return imp(a[2])
def exbody(j,z):a,f=imp(j);assert f==F and t[a][0]=='Q'and t[t[a][1]]==('NUM',z);b,f=imp(t[a][2]);assert f==F;return b
def exD(j,z):return both(exbody(j,z))
@lru_cache(None)
def fv(j):
 a=t[j]
 if a[0]=='NUM':return frozenset()
 if a[0]in('R','E'):return frozenset(t[k][1]for k in a[1:])
 if a[0]=='I':return fv(a[1])|fv(a[2])
 assert a[0]=='Q';return fv(a[2])-{t[a[1]][1]}
@lru_cache(None)
def labs(j):
 a=t[j]
 if a[0]=='NUM':return frozenset()
 if a[0]in('R','E'):return frozenset(t[k][1]for k in a[1:])
 if a[0]=='I':return labs(a[1])|labs(a[2])
 assert a[0]=='Q';return labs(a[2])|{t[a[1]][1]}
@lru_cache(None)
def sub(j,a,b):
 z=t[j]
 if z[0]=='NUM':return j
 if z[0]in('R','E'):return mk(z[0],*[N(b if t[k][1]==a else t[k][1])for k in z[1:]])
 if z[0]=='I':return I(sub(z[1],a,b),sub(z[2],a,b))
 assert z[0]=='Q';v=t[z[1]][1];q=z[2]
 if v==a or a not in fv(q):return j
 if v==b:
  fresh=1+max(labs(q)|{a,b});q=sub(q,v,fresh);v=fresh
 return Q(v,sub(q,a,b))
def fields(j):
 dr,j=allD(j,29);ds,j=allD(j,30);ws,j=imp(j);ps,j=imp(j);dt,j=exD(j,31);du,j=exD(j,32);wt,j=both(j);pt,un=both(j);return [dr,ds,ws,ps,dt,du,wt,pt,un]
def pparts(j):
 r=t[t[j][1]][1];dr,b=allD(j,r);s=t[t[b][1]][1];ds,b=allD(b,s);well,b=imp(b);subset,p0=imp(b);return r,s,dr,ds,well,subset,p0
def clauses(j):
 out=[]
 for _ in range(10):a,j=both(j);out.append(a)
 return out+[j]
ui,xi,di=importer(u),importer(x),importer(d)
OLDU=ui(u['definitions']['OutputWholeU']);NEWU=xi(9325);old=fields(OLDU);new=fields(NEWU)
assert old==[di(j)for j in d['definitions']['old_fields']]
assert new==[xi(j)for j in(723,728,3209,8084,1006,1011,4246,9292,9301)]
pp=pparts(new[3]);op=pparts(old[3]);assert pp[:2]==(31,32)and op[:2]==(26,27)
assert pp[-1]==xi(8078)and op[-1]==di(1836)
COMMON=sub(pp[-1],31,26);assert sub(COMMON,32,27)==COMMON
G0=clauses(COMMON)[5];ULT=clauses(op[-1])[5]
assert G0==sub(xi(7537),31,26)and ULT==di(1295)and fv(G0)==fv(ULT)=={1,26}
assert t[G0][0]=='Q'and t[t[G0][1]]==('NUM',33)
g28,rest=imp(sub(t[G0][2],33,28));assert t[rest][0]=='Q'and t[t[rest][1]]==('NUM',34)
G1=Q(28,I(g28,Q(29,sub(t[rest][2],34,29))))
_,q29=allD(G1,28);g29,C0=allD(q29,29)
e28,rest=allD(ULT,28);e29,C3=allD(rest,29)
assert(e28,e29)==(D(28,29),D(29,30))
G2=Q(28,I(e28,Q(29,I(e29,C0))))
row,ex36=both(sub(exbody(C0,35),35,30));C1=EX(30,AND(row,EX(31,sub(exbody(ex36,36),36,31))))
dr,rest=exD(C1,30);ds,wf0=exD(rest,31);W0,F0=both(wf0)
er,rest=exD(C3,30);es,wf1=exD(rest,31);W1,F1=both(wf1)
assert(dr,ds,er,es)==(D(30,36),D(31,37),D(30,31),D(31,32))
C2=EX(30,AND(er,EX(31,AND(es,wf0))))
assert C2!=C3 and fv(C0)==fv(C1)==fv(C2)==fv(C3)=={1,26,28,29}
DEF_EXPECT={'outer':{'CanonicalCommonGamma5':G0,'OuterAlignedGamma5':G1,'UltimateIntermediateGamma5':ULT,'CanonicalCommonP0':COMMON,'IntermediateP0':op[-1]},'parameter_domains':{'InputOuterAlignedGamma5':G1,'OutputDomainAlignedGamma5':G2,'UltimateIntermediateGamma5':ULT,'CanonicalInnerBodyRetained':C0,'UltimateInnerBodyUnproved':C3},'witness':{'InputInnerWitness':C0,'OutputWitnessAligned':C1,'UltimateInnerTarget':C3,'ParameterPrefixBefore':G2},'inner_domains':{'InputWitnessAlignedGamma5':C1,'OutputInnerDomainsAlignedGamma5':C2,'UltimateInnerTarget':C3,'CanonicalWellFilterRetained':wf0,'UltimateWellFilterUnproved':wf1},'well':{'RetainedCanonicalWell':W0,'TargetIntermediateWell':W1,'CanonicalFilterRetained':F0,'TargetFilterUnproved':F1,'InputInnerDomainsAlignedGamma5':C2,'UltimateInnerTarget':C3},'filter':{'RetainedCanonicalFilter':F0,'TargetIntermediateFilter':F1,'RetainedCanonicalWell':W0,'TargetIntermediateWell':W1,'InputInnerDomainsAlignedGamma5':C2,'UltimateInnerTarget':C3}}
for key,defs in DEF_EXPECT.items():
 im=importer(P[key])
 for name,v in defs.items():assert im(P[key]['definitions'][name])==v
EXPECTED={'outer':I(G0,G1),'parameter_domains':I(G1,G2),'witness':I(C0,C1),'inner_domains':I(C1,C2),'well':I(W0,W1),'filter':I(F0,F1)}
# Full native libraries are replayed once each; no linked receipt is a premise.
reader=M/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay'];proved={};native=[]
for key in('outer','witness','well','filter','domain','ops'):
 c=P[key];assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 if key not in('domain','ops'):assert c['templates'][:97]==P['ops']['templates']and c['terms'][:len(P['ops']['terms'])]==P['ops']['terms']
 done,sz,dep,ct=replay(c);assert not ct.get('CODE_ALIAS_R00',0);proved[key]=done
 native.append({'parent':key,'sha256':PINS[key],'templates':len(done),'bytes':FILES[key].stat().st_size,'terms':len(c['terms'])});assert time.monotonic()-START<20
NAMES={key:P[key]['roots'][0]for key in('outer','witness','well','filter')}
ALLOWED={key:{name}for key,name in NAMES.items()};ALLOWED.update(ops={'composition','k','nativeS','distribution'},domain={'domainFreshToProbe2','domainProbe2ToFresh'})
def formula(key,name,args):
 assert key in proved and name in ALLOWED[key];c=P[key];s=proved[key][name];assert len(args)==len(s['parameters'])and not s['guards'];params=dict(zip(s['parameters'],args))
 @lru_cache(None)
 def go(j):
  if j in params:return params[j]
  a=c['terms'][j]
  if a[0]=='NUM':return mk(*a)
  assert a[0]in('I','Q','R','E');return mk(a[0],go(a[1]),go(a[2]))
 for a,b in s['disequalities']:
  aa,bb=t[go(a)],t[go(b)];assert aa[0]==bb[0]=='NUM'and aa[1]!=bb[1]
 return go(s['output'])
for key,name in NAMES.items():assert formula(key,name,[])==EXPECTED[key]
LINKPINS={'domain':PINS['domain'],'ops':PINS['ops']}
def domain_link(c,key):
 assert c['parent_pins']==LINKPINS
 if key=='parameter_domains':assert c['source_outer_alpha_pin']==PINS['outer']
 else:assert c['source_witness_alpha_pin']==PINS['witness']
 im=importer(c);out=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':assert r['parent']in LINKPINS;v=formula(r['parent'],r['export'],list(map(im,r['args'])))
  elif r['rule']=='MP':
   a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;x,v=imp(out[a]);assert x==out[b]
  else:
   assert r['rule']=='GEN';z,a=r['args'];assert type(a)is int and 0<=a<j and t[im(z)][0]=='NUM';v=mk('Q',im(z),out[a])
  assert v==im(r['formula']);out.append(v)
 assert c['endpoint']==len(out)-1 and im(c['output'])==out[-1]==EXPECTED[key]
 assert len(out)==(27 if key=='parameter_domains' else 43)
 return out[-1]
linked={key:domain_link(P[key],key)for key in('parameter_domains','inner_domains')}
rows=[]
def add(rule,args,f,**kw):rows.append({'rule':rule,'args':list(args),'formula':f,**kw});return len(rows)-1
def call(key,name,args):return add('CALL',args,formula(key,name,args),parent=key,export=name)
def use(key):return add('IMPORT_COMPONENT',[],linked[key],component=key)
def mp(a,b):x,y=imp(rows[a]['formula']);assert x==rows[b]['formula'];return add('MP',[a,b],y)
def compose(a,b):x,y=imp(rows[a]['formula']);yy,z=imp(rows[b]['formula']);assert y==yy;return mp(mp(call('ops','composition',[x,y,z]),a),b)
def under(d,a):x,y=imp(rows[a]['formula']);k=mp(call('ops','k',[I(x,y),d]),a);return mp(call('ops','nativeS',[d,x,y]),k)
def lift(z,a):x,y=imp(rows[a]['formula']);g=add('GEN',[N(z),a],Q(z,rows[a]['formula']));return mp(call('ops','distribution',[x,y,N(z)]),g)
def contrap(a):x,y=imp(rows[a]['formula']);return mp(call('ops','composition',[x,y,F]),a)
def left_and(a,b):x,y=imp(rows[a]['formula']);return contrap(mp(call('ops','composition',[x,y,NEG(b)]),a))
def right_and(a,b):return contrap(under(a,contrap(b)))
def exlift(z,a):return contrap(lift(z,contrap(a)))
pw=call('well',NAMES['well'],[]);pf=call('filter',NAMES['filter'],[])
wf=compose(left_and(pw,F0),right_and(W1,pf));assert rows[wf]['formula']==I(wf0,wf1)
support=exlift(31,right_and(es,wf));inner=exlift(30,right_and(er,support));assert rows[inner]['formula']==I(C2,C3)
pwit=call('witness',NAMES['witness'],[]);pid=use('inner_domains');completeinner=compose(compose(pwit,pid),inner);assert rows[completeinner]['formula']==I(C0,C3)
objects=lift(28,under(e28,lift(29,under(e29,completeinner))));assert rows[objects]['formula']==I(G2,ULT)
po=call('outer',NAMES['outer'],[]);pd=use('parameter_domains');final=compose(compose(po,pd),objects);assert rows[final]['formula']==I(G0,ULT)
DEFS={'CanonicalCommonGamma5':G0,'UltimateIntermediateGamma5':ULT,'CanonicalP0_8078':pp[-1],'CaptureSafeCommonP0':COMMON,'IntermediateP0':op[-1],'OriginalCanonicalP8084':new[3],'OriginalIntermediateP':old[3],'OuterAlignedGamma5':G1,'ParameterDomainsAlignedGamma5':G2,'CanonicalInnerWitness':C0,'WitnessAlignedInner':C1,'InnerDomainsAligned':C2,'TargetInnerWitness':C3,'RetainedWell':W0,'TargetWell':W1,'RetainedFilter':F0,'TargetFilter':F1,'InputWholeU':OLDU,'CanonicalWholeU9325':NEWU}
terms=[];pool={}
@lru_cache(None)
def put(j):
 a=t[j];v=a if a[0]=='NUM'else(a[0],put(a[1]),put(a[2]))
 if v not in pool:pool[v]=len(terms);terms.append(list(v))
 return pool[v]
serialized=[]
for r in rows:
 z=copy.deepcopy(r);z['formula']=put(r['formula'])
 if r['rule']=='CALL':z['args']=[put(v)for v in r['args']]
 elif r['rule']=='GEN':z['args'][0]=put(r['args'][0])
 serialized.append(z)
CERT={'format':'complete-canonical-input-p-gamma5-linked-v1','terms':terms,'parent_pins':PINS,'parent_files':{k:str(p.relative_to(W)).replace('\\','/')for k,p in FILES.items()},'review_gates':{k:{'path':str(p.relative_to(W)).replace('\\','/'),'sha256':pin}for k,(p,pin)in REVS.items()},'source_pins':{'intermediate_U':UP,'canonical_X0':XP,'field_intake':DP},'source_positions':{'canonical_P':8084,'canonical_P0':8078,'original_Gamma5':7537,'intermediate_P0':1836,'target_Gamma5':1295,'clause_index':5},'definitions':{k:put(v)for k,v in DEFS.items()},'proof':serialized,'endpoint':final,'output':put(I(G0,ULT)),'meaning':'Complete exact Gamma5 implication from the sixth conjunct of capture-safe S(canonical P0_8078,31,26) to literal intermediate Gamma5_1295. Same Ex30/31 witnesses and object28/29 scopes; actual finite parents replayed. No fullP0/P/U/X0 or kernel theorem.'}
SOURCE_PINS=copy.deepcopy(CERT['source_pins']);SOURCE_POS=copy.deepcopy(CERT['source_positions']);REVIEW_GATES=copy.deepcopy(CERT['review_gates']);PARENT_FILES=copy.deepcopy(CERT['parent_files'])
def check(c):
 assert c['format']==CERT['format']and c['parent_pins']==PINS and c['parent_files']==PARENT_FILES
 assert c['source_pins']==SOURCE_PINS and c['source_positions']==SOURCE_POS and c['review_gates']==REVIEW_GATES
 im=importer(c);assert {k:im(v)for k,v in c['definitions'].items()}==DEFS
 done=[];uses=[];gens=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':v=formula(r['parent'],r['export'],list(map(im,r['args'])))
  elif r['rule']=='IMPORT_COMPONENT':assert r['args']==[]and r['component']in linked;v=linked[r['component']];uses.append(r['component'])
  elif r['rule']=='MP':
   a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;x,v=imp(done[a]);assert x==done[b]
  else:
   assert r['rule']=='GEN';z,a=r['args'];assert type(a)is int and 0<=a<j and t[im(z)][0]=='NUM';v=mk('Q',im(z),done[a]);gens.append(t[im(z)][1])
  assert v==im(r['formula']);done.append(v)
 assert len(done)==len(rows)and c['endpoint']==len(done)-1 and im(c['output'])==done[-1]==I(G0,ULT)
 assert uses==['inner_domains','parameter_domains']and gens==[31,30,29,28]
 return done
check(CERT);negative=[]
def reject(label,edit):
 assert time.monotonic()-START<20
 bad=copy.deepcopy(CERT);edit(bad)
 try:check(bad)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError(('accepted invalid consumer',label))
reject('wrong full-source pin',lambda c:c['source_pins'].__setitem__('canonical_X0','0'*64))
reject('wrong clause ordinal',lambda c:c['source_positions'].__setitem__('clause_index',4))
reject('forged filter parent',lambda c:c['parent_pins'].__setitem__('filter','0'*64))
reject('wrong target clause',lambda c:c['definitions'].__setitem__('UltimateIntermediateGamma5',c['definitions']['CanonicalCommonGamma5']))
reject('receipt as proof export',lambda c:c['proof'][0].__setitem__('export','PASS'))
reject('unchecked substitution',lambda c:c['proof'][0].__setitem__('rule','SUBST'))
reject('swapped field proof',lambda c:c['proof'][0].update(parent='filter',export=NAMES['filter']))
mi=next(j for j,r in enumerate(serialized)if r['rule']=='MP');gi=next(j for j,r in enumerate(serialized)if r['rule']=='GEN');ii=next(j for j,r in enumerate(serialized)if r['rule']=='IMPORT_COMPONENT')
reject('self MP',lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
reject('future GEN',lambda c:c['proof'][gi]['args'].__setitem__(1,gi))
reject('wrong witness GEN',lambda c:c['proof'][gi]['args'].__setitem__(0,put(N(29))))
reject('invented linked premise',lambda c:c['proof'][ii].__setitem__('component','unprovedGamma5'))
reject('wrong domain-stage premise',lambda c:c['proof'][ii].__setitem__('component','parameter_domains'))
reject('unconditional target',lambda c:c.__setitem__('output',c['definitions']['UltimateIntermediateGamma5']))
reject('fullP overclaim',lambda c:c.__setitem__('output',c['definitions']['OriginalCanonicalP8084']))
# Actual finite parent corruption bypasses the successful parent cache.
bad=copy.deepcopy(P['filter']);bad['templates'][-1]['disequalities'].pop(50)
try:replay(bad)
except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append('actual filter parent missing guard')
else:raise AssertionError('corrupt parent accepted')
# Actual linked domain inference, not merely a forged metadata pin.
bad=copy.deepcopy(P['inner_domains']);j=next(j for j,r in enumerate(bad['proof'])if r['rule']=='GEN');bad['proof'][j]['args'][1]=j
try:domain_link(bad,'inner_domains')
except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append('actual inner-domain future GEN')
else:raise AssertionError('corrupt linked parent accepted')
raw=(json.dumps(CERT,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(terms)<=50000 and len(t)<=50000 and time.monotonic()-START<25
# Replay the exact serialized representation before saving.
check(json.loads(raw));outpath=H/'native-canonical-u-input-p-gamma5-complete-linked-certificate.json'
with outpath.open('xb')as f:f.write(raw)
report={'status':'COMPLETE_CANONICAL_INPUT_P_GAMMA5_FINITE_LINKED_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'native_parents':native,'linked_parent_rows':{'parameter_domains':27,'inner_domains':43},'new_rows':len(rows),'new_closed_GEN_labels':[31,30,29,28],'bytes':len(raw),'serialized_terms':len(terms),'working_terms':len(t),'review_gates':REVIEW_GATES,'source_positions':SOURCE_POS,'free_labels':[1,26],'negative_controls':negative,'seconds':time.monotonic()-START,'saved_JSON_readback':True,'scope':CERT['meaning'],'actual_filter_saved_terms':len(P['filter']['terms'])}
with(H/'canonical-u-input-p-gamma5-complete-linked-generation.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k not in('native_parents','review_gates')},indent=2))
