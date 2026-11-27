"""Exact complete output-P; requires actual saved output-P0 and recursive verifier."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import argparse,copy,hashlib,json,sys,time
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
OUT=HERE/'native-canonical-output-p-complete-linked-certificate.json';REC=HERE/'complete-generation.json'
assert not OUT.exists()and not REC.exists()
ap=argparse.ArgumentParser();ap.add_argument('--p0-file',required=True);ap.add_argument('--p0-pin',required=True);ap.add_argument('--p0-export',required=True);ap.add_argument('--verifier-file',required=True);ap.add_argument('--verifier-pin',required=True);args=ap.parse_args()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
vp=(W/args.verifier_file).resolve();assert vp.is_relative_to(W.resolve())and sha(vp)==args.verifier_pin
ns={'__file__':str(vp),'__name__':'linked_native_engine'};exec(compile(vp.read_text(encoding='utf-8-sig'),str(vp),'exec'),ns)
g=ns['source_context']();eng=ns['Engine'](g,start=START,limit=23)
ts=g['ts'];mk=g['mk'];N=g['N'];I=g['I'];Q=g['Q'];split=g['unpack'];sub=g['sub'];free=g['free'];parts=g['pparts']
ip=W/'lanes/integration/q-canonical-output-p-intake/output-p-intake.json';IPIN='2be21faced617af54569fff9584de5d31241d98400f58a3d39c558d334b7f2aa';assert sha(ip)==IPIN
intake=json.loads(ip.read_bytes());im=g['load_dag'](intake)
# Reconstruct both full output-P occurrences from complete C1/U ancestry.
j=g['at']('canonical',9457)
for side in intake['canonical_C1_to_U_path']:
 assert side in(1,2)and ts[j][0]in('I','Q');j=ts[j][side]
assert j==g['new']==g['at']('canonical',9325)
P=g['nf'][7];T=g['of'][7];assert P==g['at']('canonical',9292)and T==g['at']('fields',2923)
for key,u,p in [('canonical',g['new'],P),('intermediate',g['old'],T)]:
 sign=1;j=u
 for side in intake['U_polarity_paths'][key]['output_P']:
  assert side in(1,2)and ts[j][0]in('I','Q')
  if ts[j][0]=='I'and side==1:sign=-sign
  j=ts[j][side]
 assert j==p and sign==1
pc=parts(P);pt=parts(T)
assert pc[:2]==(33,34)and pt[:2]==(28,29)
assert list(pc[2:])==[g['at']('canonical',x)for x in [1619,2089,5288,8325,9286]]
assert list(pt[2:])==[g['at']('fields',x)for x in [26,31,542,1928,2917]]
prior_captures=len(g['captures'])
v,b=split(P,'Q');assert v==N(33);First=Q(28,sub(b,33,28))
v,b=split(First,'Q');assert v==N(28);d,inner=split(b);v,b=split(inner,'Q');assert v==N(34)
SecondBefore=inner;SecondAfter=Q(29,sub(b,34,29));Aligned=Q(28,I(d,SecondAfter))
assert len(g['captures'])==prior_captures
r,s,DRc,DSc,Wc,Sc,Cc=parts(Aligned);rr,ss,DRi,DSi,Wi,Si,Ci=parts(T)
assert(r,s,rr,ss)==(28,29,28,29)
assert Cc==sub(pc[-1],33,28)and sub(Cc,34,29)==Cc and Ci==g['at']('fields',2917)
assert Wc==sub(sub(g['at']('canonical',5288),33,28),34,29)
assert Sc==sub(sub(g['at']('canonical',8325),33,28),34,29)
DM=lambda r,p:Q(p,I(g['R'](1,p),g['R'](r,p)))
assert(DRc,DSc,DRi,DSi)==tuple(DM(*p)for p in[(28,34),(29,35),(28,29),(29,30)])
assert free(P)==free(First)==free(Aligned)==free(T)=={1,31}
assert free(Wc)==free(Wi)=={1,28,29}and free(Sc)==free(Si)=={1,28,31}and free(Cc)==free(Ci)=={1,28}
DEFS={'IntermediateOutputP2923':T,'CanonicalOutputP9292':P,'CanonicalOutputPFirstAligned':First,'CanonicalOutputPBothAligned':Aligned,'CanonicalSecondBinderBefore':SecondBefore,'CanonicalSecondBinderAfter':SecondAfter,'IntermediateWell':Wi,'RetainedCanonicalWell':Wc,'IntermediateSubset':Si,'RetainedCanonicalSubset':Sc,'IntermediateP0_2917':Ci,'RetainedCanonicalP0':Cc,'OriginalCanonicalP0_9286':pc[-1],'IntermediateRowDomain':DRi,'IntermediateSupportDomain':DSi,'RetainedCanonicalRowDomain':DRc,'RetainedCanonicalSupportDomain':DSc}
assert all(im[intake['definitions'][k]]==v for k,v in DEFS.items())
Mi=I(Wi,I(Si,Ci));Mc=I(Wc,I(Sc,Cc));DEFS.update(IntermediateGuardMatrix=Mi,RetainedCanonicalGuardMatrix=Mc)
PARENTS={
 'p0':(args.p0_file,args.p0_pin,args.p0_export),
 'well':('lanes/integration/q-output-p-guards/native-output-p-well-certificate.json','ba7edf00b2e2376083f687d91f64b5340bb1daaa3978cfec3b6d5e72cd0f27c6','canonicalOutputPRetainedCanonicalWellToIntermediateWell542'),
 'subset':('lanes/integration/q-output-p-guards/native-output-p-subset-certificate.json','463b9d5704695795655e5b6c81d9b9720a1292a9e40b884592d57eff622e85fc','canonicalOutputPRetainedCanonicalSubsetToIntermediateSubset1928'),
 'domain28':('lanes/integration/q-output-p-guard-assembly/native-domain28-linked-certificate.json','96ea0fcb28183fffa52058d9681fbb008843416849cd144333f272f21d46e150','canonicalOutputPRetainedDomain28ToIntermediateProbe'),
 'domain29':('lanes/integration/q-output-p-guard-assembly/native-domain29-linked-certificate.json','53a364283ea205e6b5c1b0b9b2e08d3484406f2af750fe74028133ab0946dd1d','canonicalOutputPRetainedDomain29ToIntermediateProbe'),
 'first_reverse':('lanes/integration/q-output-p-outer/native-output-p-outer-first-reverse-certificate.json','aa31b9611f76fdba7f012a2f5763467a37def24d69805fa43136795319b022a7','canonicalOutputPFirstOuterReverse'),
 'second_reverse':('lanes/integration/q-output-p-outer/native-output-p-outer-second-reverse-certificate.json','e548ec99809607e8e8d322bf950ed50369fc372fd04a60ffec8731f79fe244cd','canonicalOutputPSecondOuterReverse'),
 'ops':('lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c',None)}
FILES={k:v[0]for k,v in PARENTS.items()};PINS={k:v[1]for k,v in PARENTS.items()}
ALLOWED={k:{v[2]}for k,v in PARENTS.items()if v[2]};ALLOWED['ops']={'composition','k','nativeS','distribution'}
def formula(k,n,args):
 assert n in ALLOWED[k];p,pin,_=PARENTS[k];return eng.call(p,pin,n,tuple(args))
rows=[]
def add(rule,args,form,**kw):rows.append({'rule':rule,'args':list(args),'formula':form,**kw});return len(rows)-1
def call(k,n,args):return add('CALL',args,formula(k,n,args),parent=k,export=n)
def use(k):return call(k,PARENTS[k][2],[])
def mp(a,b):x,y=split(rows[a]['formula']);assert x==rows[b]['formula'];return add('MP',[a,b],y)
def compose(a,b):
 x,y=split(rows[a]['formula']);yy,z=split(rows[b]['formula']);assert y==yy
 return mp(mp(call('ops','composition',[x,y,z]),a),b)
def under(d,a):
 x,y=split(rows[a]['formula']);q=mp(call('ops','k',[I(x,y),d]),a)
 return mp(call('ops','nativeS',[d,x,y]),q)
def change_imp(back,forward):
 new,old=split(rows[back]['formula']);x,y=split(rows[forward]['formula'])
 keep=under(old,forward);change=mp(call('ops','composition',[new,old,y]),back)
 return compose(keep,change)
def lift(z,a):
 x,y=split(rows[a]['formula']);q=add('GEN',[N(z),a],Q(z,rows[a]['formula']))
 return mp(call('ops','distribution',[x,y,N(z)]),q)
# A missing or unproved P0 stops before any certificate is emitted.
p0=use('p0');assert rows[p0]['formula']==I(Ci,Cc)
sb=use('subset');assert rows[sb]['formula']==I(Sc,Si)
well=use('well');assert rows[well]['formula']==I(Wc,Wi)
d28=use('domain28');d29=use('domain29')
assert rows[d28]['formula']==I(DRc,DRi)and rows[d29]['formula']==I(DSc,DSi)
ssproof=change_imp(sb,p0);assert rows[ssproof]['formula']==I(I(Si,Ci),I(Sc,Cc))
matrix=change_imp(well,ssproof);assert rows[matrix]['formula']==I(Mi,Mc)
support=lift(29,change_imp(d29,matrix));aligned=lift(28,change_imp(d28,support));assert rows[aligned]['formula']==I(T,Aligned)
second=use('second_reverse');first=use('first_reverse')
assert rows[second]['formula']==I(Aligned,First)and rows[first]['formula']==I(First,P)
final=compose(compose(aligned,second),first);assert rows[final]['formula']==I(T,P)
terms=[];pool={}
@lru_cache(None)
def put(j):
 t=ts[j];u=t if t[0]=='NUM'else(t[0],put(t[1]),put(t[2]));assert u[0]in('NUM','I','Q','R','E')
 if u not in pool:assert len(terms)<50000;pool[u]=len(terms);terms.append(list(u))
 return pool[u]
serial=[]
for r in rows:
 t=copy.deepcopy(r);t['formula']=put(r['formula'])
 if r['rule']=='CALL':t['args']=[put(j)for j in r['args']]
 if r['rule']=='GEN':t['args'][0]=put(r['args'][0])
 serial.append(t)
sourcepins={'canonical_X0':g['SOURCE']['canonical'][1],'intermediate_U':g['SOURCE']['whole_u'][1],'field_intake':g['SOURCE']['fields'][1],'output_intake':IPIN}
positions={'canonical_C1':9457,'canonical_U':9325,'canonical_output_p':9292,'intermediate_output_p':2923,'target_outer_alignment':[[33,28],[34,29]],'canonical_well':5288,'intermediate_well':542,'canonical_subset':8325,'intermediate_subset':1928,'canonical_p0':9286,'intermediate_p0':2917,'intermediate_domain_probes':[29,30],'retained_domain_probes':[34,35]}
scope='Exact complete intermediateOutputP2923 -> canonicalOutputP9292, consuming actual complete P0, contravariant Well/Subset/domain proofs and both target reverse outer binder proofs. No complete U/X0, intended-theory, machine or kernel theorem.'
cert={'format':'complete-canonical-output-p-linked-v1','export':'intermediateOutputPToCanonical','terms':terms,'parent_pins':PINS,'parent_files':FILES,'source_pins':sourcepins,'source_positions':positions,'definitions':{k:put(v)for k,v in DEFS.items()},'proof':serial,'endpoint':final,'output':put(I(T,P)),'scope':scope}
def check(c):
 assert c['format']==cert['format']and c['export']==cert['export']and c['parent_pins']==PINS and c['parent_files']==FILES
 assert c['source_pins']==sourcepins and c['source_positions']==positions
 cm=g['load_dag'](c);assert{k:cm[v]for k,v in c['definitions'].items()}==DEFS
 values=[];deps=[];calls={};gens=[]
 for j,r in enumerate(c['proof']):
  rule,a=r['rule'],r['args']
  if rule=='CALL':v=formula(r['parent'],r['export'],[cm[x]for x in a]);deps.append([]);calls[j]=r['parent']
  elif rule=='MP':
   assert len(a)==2 and all(type(z)is int and 0<=z<j for z in a);x,v=split(values[a[0]]);assert x==values[a[1]];deps.append(a)
  else:
   assert rule=='GEN'and len(a)==2;z,p=a;assert type(p)is int and 0<=p<j and ts[cm[z]][0]=='NUM'
   v=mk('Q',cm[z],values[p]);deps.append([p]);gens.append(ts[cm[z]][1])
  assert v==cm[r['formula']];values.append(v)
 assert c['endpoint']==len(values)-1 and cm[c['output']]==values[-1]==I(T,P)and gens==[29,28]
 reached=set();todo=[c['endpoint']]
 while todo:
  j=todo.pop()
  if j not in reached:reached.add(j);todo.extend(deps[j])
 assert reached==set(range(len(values)))and{calls[j]for j in reached if j in calls}==set(PARENTS)
 return len(reached)
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(terms)<50000
check(cert)
with OUT.open('xb')as f:f.write(raw)
pin=sha(OUT);saved=json.loads(OUT.read_bytes());check(saved)
proved=eng.prove(str(OUT.relative_to(W)),pin);assert proved['formula']==I(T,P)
neg=[]
def reject(label,edit):
 bad=copy.deepcopy(saved);edit(bad)
 # Keep corruption formulas structurally valid; reject their meaning, not dangling IDs.
 bad['terms']=copy.deepcopy(terms)
 try:check(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):neg.append(label)
 else:raise AssertionError(('corruption accepted',label))
mi=next(j for j,r in enumerate(serial)if r['rule']=='MP');gi=next(j for j,r in enumerate(serial)if r['rule']=='GEN');pi=next(j for j,r in enumerate(serial)if r.get('parent')=='p0');wi=next(j for j,r in enumerate(serial)if r.get('parent')=='well')
reject('forged P0 pin',lambda c:c['parent_pins'].__setitem__('p0','0'*64))
reject('unproved substitution',lambda c:c['proof'][0].__setitem__('rule','SUBST'))
reject('future MP premise',lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
reject('future GEN premise',lambda c:c['proof'][gi]['args'].__setitem__(1,gi))
reject('wrong GEN binder',lambda c:c['proof'][gi]['args'].__setitem__(0,put(N(28))))
reject('P0 supplied by unrelated leaf',lambda c:c['proof'][pi].update(parent='subset',export=PARENTS['subset'][2]))
reject('Well supplied by Subset',lambda c:c['proof'][wi].update(parent='subset',export=PARENTS['subset'][2]))
reject('unconditional target',lambda c:c.__setitem__('output',c['definitions']['CanonicalOutputP9292']))
reject('reversed whole implication',lambda c:c.__setitem__('output',put(I(P,T))))
reject('dropped Subset antecedent',lambda c:c['definitions'].__setitem__('RetainedCanonicalSubset',c['definitions']['RetainedCanonicalWell']))
reject('premature domain conversion',lambda c:c['definitions'].__setitem__('RetainedCanonicalRowDomain',c['definitions']['IntermediateRowDomain']))
reject('wrong ambient relation',lambda c:c['definitions'].__setitem__('IntermediateSubset',put(sub(Si,31,29))))
reject('stopped before outer reverse',lambda c:c.__setitem__('output',put(I(T,Aligned))))
for key in ['well','subset']:
 bad=copy.deepcopy(eng.cache[PINS[key]]['certificate']);bad['templates'][-1]['disequalities'].pop(0)
 try:eng.native_replay(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):neg.append(key+' actual native required guard removed')
 else:raise AssertionError('native guard corruption accepted')
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'EXACT_COMPLETE_OUTPUT_P_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW','producer_sha256':sha(Path(__file__)),'verifier_file':args.verifier_file,'verifier_sha256':args.verifier_pin,'command_arguments':sys.argv[1:],'certificate_sha256':pin,'export':cert['export'],'parent_pins':PINS,'parent_files':FILES,'source_pins':sourcepins,'source_positions':positions,'source_free_labels':[1,31],'closed_GEN_labels':[29,28],'linked_rows':len(rows),'reachable_linked_rows':check(saved),'bytes':len(raw),'serialized_terms':len(terms),'unique_replayed_files':eng.files,'recursive_metrics':eng.metrics,'native_guard_checks':eng.guard_checks,'negative_controls':neg,'seconds':time.monotonic()-START,'scope':scope}
with REC.open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({k:report[k]for k in['status','producer_sha256','certificate_sha256','export','linked_rows','bytes','serialized_terms','native_guard_checks','negative_controls','seconds','scope']},indent=2));print('receipt_sha256',sha(REC))
