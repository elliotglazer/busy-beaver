"""Actual linked guard/domain assembly; requires a saved, fully replayable P0 proof."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import argparse,copy,hashlib,importlib.util,json,sys,time
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
OUT=HERE/'native-input-p-guard-assembly-linked-certificate.json';REC=HERE/'guard-assembly-generation.json'
assert not OUT.exists()and not REC.exists()
ap=argparse.ArgumentParser();ap.add_argument('--p0-file',required=True);ap.add_argument('--p0-pin',required=True);ap.add_argument('--verifier-file',required=True);ap.add_argument('--verifier-pin',required=True);args=ap.parse_args()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
vp=(W/args.verifier_file).resolve();assert vp.is_relative_to(W.resolve())and sha(vp)==args.verifier_pin
engine_namespace={'__file__':str(vp),'__name__':'linked_native_engine'};exec(compile(vp.read_text(encoding='utf-8-sig'),str(vp),'exec'),engine_namespace)
g=engine_namespace['source_context']();eng=engine_namespace['Engine'](g,start=START,limit=23)
ts=g['ts'];mk=g['mk'];N=g['N'];I=g['I'];Q=g['Q'];split=g['unpack'];sub=g['sub'];free=g['free'];parts=g['pparts']
P=g['nf'][3];T=g['of'][3];assert P==g['at']('canonical',8084)and T==g['at']('fields',1842)
v,b=split(P,'Q');assert v==N(31);Pfirst=Q(26,sub(b,31,26))
v,b=split(Pfirst,'Q');assert v==N(26);d,inner=split(b);v,b=split(inner,'Q');assert v==N(32)
Aligned=Q(26,I(d,Q(27,sub(b,32,27))))
r,s,DR0,DS0,W0,S0,C0=parts(Aligned);rr,ss,DR1,DS1,W1,S1,C1=parts(T)
assert(r,s,rr,ss)==(26,27,26,27)and C0==g['common']and C1==g['tp'][-1]
DM=lambda r,p:Q(p,I(g['R'](1,p),g['R'](r,p)))
assert(DR0,DS0,DR1,DS1)==tuple(DM(*p)for p in[(26,32),(27,33),(26,27),(27,28)])
assert free(Aligned)==free(T)=={1,29}and free(W0)==free(W1)=={1,26,27}and free(S0)==free(S1)=={1,26,29}
DEFS={'BothOuterAlignedP':Aligned,'IntermediateInputP1842':T,'RetainedCanonicalDomain26':DR0,'RetainedCanonicalDomain27':DS0,'IntermediateDomain26':DR1,'IntermediateDomain27':DS1,'RetainedCanonicalWell':W0,'IntermediateWell307':W1,'RetainedCanonicalSubset':S0,'IntermediateSubset408':S1,'CanonicalCommonP0':C0,'IntermediateP0_1836':C1,'RetainedGuardMatrix':I(W0,I(S0,C0)),'IntermediateGuardMatrix':I(W1,I(S1,C1))}
ip=W/'lanes/integration/q-canonical-input-p-enclosing/enclosing-input-p-intake.json';IPIN='26c524f2f972c11b5bf4c5863bd69750dd720f1d706d95e4e3e584d05a84bdb4';assert sha(ip)==IPIN
intake=json.loads(ip.read_bytes());im=g['load_dag'](intake)
assert all(im[intake['definitions'][k]]==v for k,v in DEFS.items())
PARENTS={
 'p0':(args.p0_file,args.p0_pin,'canonicalInputP0ToIntermediate'),
 'well':('lanes/integration/q-input-p-well/native-enclosing-input-p-well-certificate.json','58e1a9e0c39c54299237cc72f1ed58ac00af3b705e8f0ae81c4c9d2f5b286fd3','canonicalInputPIntermediateWell307ToRetainedCanonicalWell'),
 'subset':('lanes/integration/q-input-p-subset/native-input-p-subset-certificate.json','f17e2073259d05058de83c062b9cbf6b698cbd21a16c1eff606281db978e19a6','canonicalInputPIntermediateSubsetToRetainedCanonical'),
 'domain':('lanes/q-machine/viable-alternative/native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089',None),
 'ops':('lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c',None)}
FILES={k:v[0]for k,v in PARENTS.items()};PINS={k:v[1]for k,v in PARENTS.items()}
ALLOWED={k:{v[2]}for k,v in PARENTS.items()if v[2]};ALLOWED.update(domain={'domainFreshToProbe2','domainProbe2ToFresh'},ops={'composition','k','nativeS','distribution'})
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
def domain(row,old,new):
 return compose(call('domain','domainFreshToProbe2',[N(row),N(old)]),call('domain','domainProbe2ToFresh',[N(row),N(new)]))
# These are actual five-row domain proofs, never assumed arrows or copied receipts.
d26=domain(26,27,32);d27=domain(27,28,33)
assert rows[d26]['formula']==I(DR1,DR0)and rows[d27]['formula']==I(DS1,DS0)
# An unavailable, mismatched or unproved P0 dependency stops here, before output.
p0=use('p0');assert rows[p0]['formula']==I(C0,C1)
sb=use('subset');assert rows[sb]['formula']==I(S1,S0)
well=use('well');assert rows[well]['formula']==I(W1,W0)
ssproof=change_imp(sb,p0);assert rows[ssproof]['formula']==I(I(S0,C0),I(S1,C1))
matrix=change_imp(well,ssproof);assert rows[matrix]['formula']==I(DEFS['RetainedGuardMatrix'],DEFS['IntermediateGuardMatrix'])
support=lift(27,change_imp(d27,matrix))
final=lift(26,change_imp(d26,support));assert rows[final]['formula']==I(Aligned,T)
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
sourcepins={'canonical_X0':g['SOURCE']['canonical'][1],'intermediate_U':g['SOURCE']['whole_u'][1],'field_intake':g['SOURCE']['fields'][1],'enclosing_intake':IPIN}
positions={'original_input_p':8084,'target_input_p':1842,'outer_alignment':[[31,26],[32,27]],'original_well':4246,'target_well':307,'original_subset':7117,'target_subset':408,'original_p0':8078,'target_p0':1836,'intermediate_domain_probes':[27,28],'retained_domain_probes':[32,33]}
cert={'format':'complete-canonical-input-p-guard-assembly-linked-v1','export':'canonicalInputPAlignedToIntermediate','terms':terms,'parent_pins':PINS,'parent_files':FILES,'source_pins':sourcepins,'source_positions':positions,'definitions':{k:put(v)for k,v in DEFS.items()},'proof':serial,'endpoint':final,'output':put(I(Aligned,T)),'scope':'Exact BothOuterAlignedP -> IntermediateInputP1842 using paid domain, Well, Subset and complete P0 suppliers. Outer-alpha conversion is excluded. No full original-P, U/X0, machine or kernel theorem.'}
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
 assert c['endpoint']==len(values)-1 and cm[c['output']]==values[-1]==I(Aligned,T)and gens==[27,26]
 reached=set();todo=[c['endpoint']]
 while todo:
  j=todo.pop()
  if j not in reached:reached.add(j);todo.extend(deps[j])
 assert reached==set(range(len(values)))and {calls[j]for j in reached if j in calls}==set(PARENTS)
 return len(reached)
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(terms)<50000
check(cert);OUT.write_bytes(raw);pin=sha(OUT);saved=json.loads(OUT.read_bytes());check(saved)
proved=eng.prove(str(OUT.relative_to(W)),pin);assert proved['formula']==I(Aligned,T)
neg=[]
def reject(label,edit):
 bad=copy.deepcopy(saved);edit(bad)
 try:check(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):neg.append(label)
 else:raise AssertionError(('corruption accepted',label))
mi=next(j for j,r in enumerate(serial)if r['rule']=='MP');gi=next(j for j,r in enumerate(serial)if r['rule']=='GEN');pi=next(j for j,r in enumerate(serial)if r.get('parent')=='p0');wi=next(j for j,r in enumerate(serial)if r.get('parent')=='well')
reject('forged P0 pin',lambda c:c['parent_pins'].__setitem__('p0','0'*64))
reject('unproved substitution',lambda c:c['proof'][0].__setitem__('rule','SUBST'))
reject('future MP premise',lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
reject('future GEN premise',lambda c:c['proof'][gi]['args'].__setitem__(1,gi))
reject('wrong outer GEN label',lambda c:c['proof'][gi]['args'].__setitem__(0,c['proof'][-3]['args'][0]))
reject('P0 supplied by unrelated leaf',lambda c:c['proof'][pi].update(parent='subset',export=PARENTS['subset'][2]))
reject('Well supplied by Subset',lambda c:c['proof'][wi].update(parent='subset',export=PARENTS['subset'][2]))
reject('unconditional target',lambda c:c.__setitem__('output',c['definitions']['IntermediateInputP1842']))
reject('dropped Subset antecedent',lambda c:c['definitions'].__setitem__('RetainedCanonicalSubset',c['definitions']['RetainedCanonicalWell']))
reject('retained and target probes swapped',lambda c:c['definitions'].__setitem__('IntermediateDomain26',c['definitions']['RetainedCanonicalDomain26']))
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'EXACT_INPUT_P_GUARD_ASSEMBLY_PASS_PENDING_INDEPENDENT_REVIEW','producer_sha256':sha(Path(__file__)),'verifier_file':args.verifier_file,'verifier_sha256':args.verifier_pin,'command_arguments':sys.argv[1:],'certificate_sha256':pin,'export':cert['export'],'parent_pins':PINS,'parent_files':FILES,'source_pins':sourcepins,'source_positions':positions,'source_free_labels':[1,29],'closed_GEN_labels':[27,26],'linked_rows':len(rows),'reachable_linked_rows':check(saved),'bytes':len(raw),'serialized_terms':len(terms),'unique_replayed_files':eng.files,'recursive_metrics':eng.metrics,'native_guard_checks':eng.guard_checks,'negative_controls':neg,'seconds':time.monotonic()-START,'scope':cert['scope']}
REC.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:report[k]for k in['status','producer_sha256','certificate_sha256','export','linked_rows','bytes','serialized_terms','native_guard_checks','negative_controls','seconds','scope']},indent=2));print('receipt_sha256',sha(REC))
