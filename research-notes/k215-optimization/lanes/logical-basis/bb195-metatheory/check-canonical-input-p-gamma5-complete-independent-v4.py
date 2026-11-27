"""Independent whole-source and finite-linked review of canonical input-P Gamma5."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime, timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';QM=W/'lanes/q-machine/viable-alternative';START=time.monotonic()
SP='d5b0413b11bc849fa01cf9de97523e8b986269c6ba272d247548795e7c4460d0';path=H/'check-canonical-input-p-gamma5-filter-independent.py'
assert hashlib.sha256(path.read_bytes()).hexdigest()==SP
text=path.read_text(encoding='utf-8-sig');assert text.count('\nIPIN=')==1
f={'__file__':str(path)};exec(compile(text.split('\nIPIN=')[0],str(path),'exec'),f)
# This independent source-only chain does not execute a native/linked replay or producer.
ts=f['ts'];mk=f['mk'];N=f['N'];I=f['I'];Q=f['Q'];F=f['F'];imp=f['imp'];both=f['both'];AND=f['AND'];it=f['it'];fv=f['fv'];sub=f['sub'];load0=f['load'];D=f['D'];shape=f['shape'];EX=lambda z,a:I(Q(z,I(a,F)),F)
well=f['e'];innerdom=well['e'];wit=innerdom['e'];param=wit['e'];outer=param['e']
G0,G1,G2=outer['A'],outer['B'],param['B'];C0,C1,C2,C3=wit['A'],wit['B'],innerdom['B'],wit['ultimate'];ULT=outer['ultimate']
W0,W1,F0,F1=f['WA'],f['WB'],f['A'],f['B'];OLDU,NEWU=f['OLDU'],f['NEWU'];COMMON=outer['common'];cp=outer['cp'];op=outer['mparts']
assert G0==outer['clauses'](COMMON)[5]and ULT==outer['clauses'](op[-1])[5]
assert G0==sub(it(outer['X'],7537),31,26)and ULT==it(outer['D'],1295)
assert COMMON==sub(cp[-1],31,26)and sub(COMMON,32,27)==COMMON
assert outer['ad'](outer['new'][3],31)[0]==cp[0] and outer['ad'](outer['old'][3],26)[0]==op[0]
assert outer['ad'](outer['ad'](outer['new'][3],31)[1],32)[0]==cp[1]
assert outer['ad'](outer['ad'](outer['old'][3],26)[1],27)[0]==op[1]
assert cp[-1]==it(outer['X'],8078)and outer['new'][3]==it(outer['X'],8084)
assert op[-1]==it(outer['D'],1836)
assert C2==EX(30,AND(D(30,31),EX(31,AND(D(31,32),AND(W0,F0)))))
assert C3==EX(30,AND(D(30,31),EX(31,AND(D(31,32),AND(W1,F1)))))
assert ULT==Q(28,I(D(28,29),Q(29,I(D(29,30),C3))))
assert fv(G0)==fv(ULT)=={1,26}and fv(C2)==fv(C3)=={1,26,28,29}
assert fv(W0)==fv(W1)=={1,30,31}and fv(F0)==fv(F1)=={1,26,28,29,30}
sparts=shape(F0,37,38);tparts=shape(F1,32,33)
PINS={'outer':'1fdd656f6f6652ab7b0b51e270acfbb82ea42ff20d33d602ad87ceb3cf00d738','parameter_domains':'08051c118e36fbc17f6e3ee7b29eb5b66e5817fb7aeed7953e1b5bdabe274a57','witness':'5fdfdab1b4569e5c8856dd9978a8efc1afa081cf8a727f28cc39306f5c6fb541','inner_domains':'0a8a8092e79c9e514aba4be2db2b16a768ccac109b3105553a27976b3cacce31','well':'efc3fc85bab02ec7bebf994323d16122f2e8fc50ac7f418cedf74dff7b7daeca','filter':'bc1a15dfef7872e3eca0e87807df1875917a47d1d1e00988ef31cf876ad2f752','domain':'c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089','ops':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}
stems={'outer':'outer','parameter_domains':'domain-prefix','witness':'witness-alpha','inner_domains':'inner-domain-prefix','well':'well','filter':'filter'}
paths={k:E/('native-canonical-u-input-p-gamma5-'+v+'-certificate.json')for k,v in stems.items()};paths.update(domain=QM/'native-domain-probe-schema-certificate.json',ops=K/'native-neighborhood-probe-change-certificate.json')
def bounded(c):
 assert len(c['terms'])<=50000
 for j,a in enumerate(c['terms']):
  if a[0]=='NUM':assert len(a)==2 and type(a[1])is int and a[1]>=0
  elif a[0]=='VAR':assert len(a)==3 and all(type(z)is str for z in a[1:])
  else:assert len(a)==3 and a[0]in('I','Q','R','E')and all(type(k)is int and 0<=k<j for k in a[1:])
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==pin
 c=json.loads(raw);bounded(c);return c
parents={k:load(paths[k],pin)for k,pin in PINS.items()}
CP='eaffb80b79305c73f258a934ef57058eff95deaddf69b4e86d8d46f9c9f3261d';C=load(E/'native-canonical-u-input-p-gamma5-complete-linked-certificate.json',CP)
SOURCE={'intermediate_U':'ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7','canonical_X0':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','field_intake':'d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148'}
POSITIONS={'canonical_P':8084,'canonical_P0':8078,'original_Gamma5':7537,'intermediate_P0':1836,'target_Gamma5':1295,'clause_index':5}
DEFS={'CanonicalCommonGamma5':G0,'UltimateIntermediateGamma5':ULT,'CanonicalP0_8078':cp[-1],'CaptureSafeCommonP0':COMMON,'IntermediateP0':op[-1],'OriginalCanonicalP8084':outer['new'][3],'OriginalIntermediateP':outer['old'][3],'OuterAlignedGamma5':G1,'ParameterDomainsAlignedGamma5':G2,'CanonicalInnerWitness':C0,'WitnessAlignedInner':C1,'InnerDomainsAligned':C2,'TargetInnerWitness':C3,'RetainedWell':W0,'TargetWell':W1,'RetainedFilter':F0,'TargetFilter':F1,'InputWholeU':OLDU,'CanonicalWholeU9325':NEWU}
EXPECTED={'outer':I(G0,G1),'parameter_domains':I(G1,G2),'witness':I(C0,C1),'inner_domains':I(C1,C2),'well':I(W0,W1),'filter':I(F0,F1)}
# Administrative gates are checked as exact hashes, never used by the inference checker.
REVIEWS=copy.deepcopy(C['review_gates'])
for v in REVIEWS.values():assert hashlib.sha256((W/v['path']).read_bytes()).hexdigest()==v['sha256']
reader=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay'];proved={};stats=[]
for key in ('outer','witness','well','filter','domain','ops'):
 c=parents[key];assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 if key not in('domain','ops'):
  assert c['templates'][:97]==parents['ops']['templates']and c['terms'][:len(parents['ops']['terms'])]==parents['ops']['terms']
  s=c['templates'][-1];assert c['roots']==[s['name']]and not s['parameters']and not s['guards']and it(c,s['output'])==EXPECTED[key]
 done,sz,dp,ct=replay(c);assert not ct.get('CODE_ALIAS_R00',0);proved[key]=done
 stats.append({'parent':key,'sha256':PINS[key],'templates':len(done),'rows':sum(len(z['proof'])for z in c['templates'])});assert time.monotonic()-START<25
names={k:parents[k]['roots'][0]for k in('outer','witness','well','filter')}
allowed={k:{n}for k,n in names.items()};allowed.update(ops={'composition','k','nativeS','distribution'},domain={'domainFreshToProbe2','domainProbe2ToFresh'})
guards=[]
def native(key,name,args,record=False):
 assert key in allowed and name in allowed[key]
 s=proved[key][name];assert not s['guards']and len(args)==len(s['parameters']);params=tuple(zip(s['parameters'],args))
 for a,b in s['disequalities']:
  a,b=ts[it(parents[key],a,params)],ts[it(parents[key],b,params)];assert a[0]==b[0]=='NUM'and a[1]!=b[1]
  if record and key=='domain':guards.append((a[1],b[1]))
 return it(parents[key],s['output'],params)
for key,name in names.items():assert native(key,name,[])==EXPECTED[key]
def rows(c,component=None,record=False):
 bounded(c);out=[];uses=[];gens=[];calls=[]
 for j,r in enumerate(c['proof']):
  rule=r['rule']
  if rule=='CALL':
   key=r['parent'];assert key in(('domain','ops')if component else('outer','witness','well','filter','ops'))
   val=native(key,r['export'],[it(c,a)for a in r['args']],record);calls.append((j,key,r['export']))
  elif rule=='IMPORT_COMPONENT':
   assert component is None and r['args']==[]and r['component']in linked
   val=linked[r['component']];uses.append(r['component'])
  elif rule=='MP':
   a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j
   premise,val=imp(out[a]);assert premise==out[b]
  else:
   assert rule=='GEN';z,a=r['args'];assert type(a)is int and 0<=a<j
   z=it(c,z);assert ts[z][0]=='NUM';val=mk('Q',z,out[a]);gens.append((j,ts[z][1],a))
  assert val==it(c,r['formula']);out.append(val)
 assert c['endpoint']==len(out)-1 and it(c,c['output'])==out[-1]
 return out,uses,gens,calls
def domain_link(c,key,record=False):
 assert c['parent_pins']=={k:PINS[k]for k in('domain','ops')}
 if key=='parameter_domains':assert c['source_outer_alpha_pin']==PINS['outer']
 else:assert c['source_witness_alpha_pin']==PINS['witness']
 out,uses,gens,calls=rows(c,key,record)
 assert not uses and len(out)==(27 if key=='parameter_domains' else 43)and out[-1]==EXPECTED[key]
 return out[-1]
linked={key:domain_link(parents[key],key,True)for key in('parameter_domains','inner_domains')}
FILES={k:str(p.relative_to(W)).replace('\\','/')for k,p in paths.items()}
def check(c):
 assert time.monotonic()-START<25
 assert c['format']=='complete-canonical-input-p-gamma5-linked-v1'and c['parent_pins']==PINS and c['parent_files']==FILES
 assert c['source_pins']==SOURCE and c['source_positions']==POSITIONS and c['review_gates']==REVIEWS
 assert{k:it(c,j)for k,j in c['definitions'].items()}==DEFS
 out,uses,gens,calls=rows(c)
 assert len(out)==77 and out[-1]==I(G0,ULT)and uses==['inner_domains','parameter_domains']
 assert [z for _,z,_ in gens]==[31,30,29,28]
 return out,gens,calls
out,gens,calls=check(C);negative=[]
def insert(c,j):
 tt=c['terms'];pool={tuple(a):i for i,a in enumerate(tt)}
 @lru_cache(None)
 def go(v):
  a=ts[v];q=a if a[0]=='NUM'else(a[0],go(a[1]),go(a[2]))
  if q not in pool:pool[q]=len(tt);tt.append(list(q))
  return pool[q]
 return go(j)
def reject(label,edit):
 bad=copy.deepcopy(C);edit(bad)
 try:check(bad)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError(('accepted corrupted link',label))
reject('wrong full source',lambda c:c['source_pins'].__setitem__('canonical_X0','0'*64))
reject('fifth instead of sixth clause',lambda c:c['source_positions'].__setitem__('clause_index',4))
reject('wrong selected target',lambda c:c['definitions'].__setitem__('UltimateIntermediateGamma5',c['definitions']['CanonicalCommonGamma5']))
reject('changed parent hash',lambda c:c['parent_pins'].__setitem__('witness','0'*64))
reject('review used as rule',lambda c:c['proof'][0].__setitem__('rule','REVIEW_PASS'))
reject('unpaid substitution rule',lambda c:c['proof'][0].__setitem__('rule','SUBST'))
reject('open hypothesis',lambda c:c['proof'][0].__setitem__('rule','HYP'))
reject('swapped Well filter supplier',lambda c:c['proof'][0].update(parent='filter',export=names['filter']))
mi=next(j for j,r in enumerate(C['proof'])if r['rule']=='MP');ii=next(j for j,r in enumerate(C['proof'])if r['rule']=='IMPORT_COMPONENT')
reject('future MP',lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
reject('unproved component',lambda c:c['proof'][ii].__setitem__('component','fullP'))
reject('wrong domain component',lambda c:c['proof'][ii].__setitem__('component','parameter_domains'))
for j,z,_ in gens:
 reject('wrong GEN binder '+str(z),lambda c,j=j:c['proof'][j]['args'].__setitem__(0,insert(c,N(26))))
reject('unconditional target',lambda c:c.__setitem__('output',c['definitions']['UltimateIntermediateGamma5']))
reject('reversed implication',lambda c:c.__setitem__('output',insert(c,I(ULT,G0))))
reject('full P overclaim',lambda c:c.__setitem__('output',insert(c,I(outer['new'][3],outer['old'][3]))))
reject('omitted witness support domain',lambda c:c['definitions'].__setitem__('TargetInnerWitness',insert(c,EX(30,AND(D(30,31),EX(31,AND(W1,F1)))))))
reject('replaced source graph by output graph',lambda c:c['definitions'].__setitem__('TargetFilter',insert(c,sub(F1,26,30))))
# Corrupt actual dependency proofs; no metadata-only rejection or cached success.
bad=copy.deepcopy(parents['filter']);bad['templates'][-1]['disequalities'].pop(50)
try:replay(bad)
except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append('native filter required guard deleted')
else:raise AssertionError('bad native guard accepted')
for key in('parameter_domains','inner_domains'):
 bad=copy.deepcopy(parents[key]);j=next(j for j,r in enumerate(bad['proof'])if r['rule']=='GEN');bad['proof'][j]['args'][1]=j
 try:domain_link(bad,key)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(key+' actual future GEN')
 else:raise AssertionError('bad domain link accepted')
assert len(negative)==23 and len(ts)<50000 and time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_COMPLETE_CANONICAL_INPUT_P_GAMMA5_PASS','certificate_sha256':CP,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_reader_sha256':SP,'source_pins':SOURCE,'source_positions':POSITIONS,'native_parents':stats,'native_unique_libraries':len(stats),'linked_domain_rows':[27,43],'new_link_rows':len(out),'closed_GENs':gens,'source_free_labels':sorted(fv(G0)),'target_free_labels':sorted(fv(ULT)),'same_witness_labels':[30,31],'object_labels':[28,29],'filter_members_before':[37,38],'filter_members_after':[32,33],'full_two_neighborhood_halves':True,'domain_guard_instantiations':len(guards),'negative_controls':negative,'seconds':time.monotonic()-START,'working_terms':len(ts),'source_review_conditions':[],'scope':'Exact sixth conjunct of whole capture-safe S(P0_8078,31,26) -> intermediate1295 only. Actual native parents and linked components checked; no fullP0/P/U/X0 or kernel claim.'}
raw=(json.dumps(report,indent=2)+'\n').encode();p=H/'canonical-input-p-gamma5-complete-independent-check.json'
with p.open('xb')as f:f.write(raw)
print(raw.decode())
