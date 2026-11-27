"""Exact complete Gamma1 source6649 to target329 from actual paid component proofs."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
START=time.monotonic();SELF=Path(__file__).resolve();OUT=SELF.parent;W=OUT.parents[2]
K='lanes/k-schema/viable-alternative/';E='lanes/equality-seed/full-q-n-calculus/';M='lanes/logical-basis/bb195-metatheory/'
PINS={
 'lift':('lanes/integration/q-old-output-gamma1/native-old-output-gamma1-exd27-lift-linked-certificate.json','3d8003f0bf78dd329c5ebf49070148815fa8b65f42bf08569fa4091c3ee656b5'),
 'stage2':('lanes/integration/q-old-output-gamma1/native-old-output-gamma1-output-row-certificate.json','0c12391ac04771a876151219c81043bca8d97a3b11ac1bc5c033d657350563db'),
 'stage3':('lanes/integration/q-old-output-gamma1/native-old-output-gamma1-parameter-support-certificate.json','34c8ce9e0c63652d4e0664fedfef002803d6b22b0ac6f6efa79b5a48aae804b1'),
 'stage4':('lanes/integration/q-old-output-gamma1/native-old-output-gamma1-parameter-row-certificate.json','d17194a63d104c018aa8f8601b96f1d64417a927b7b1add376beb30d179468df'),
 'specialization':(E+'native-whole-c2-u-specialization22-to27-linked-certificate.json','aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6'),
 'stage1':('lanes/integration/q-old-output-gamma1/native-old-output-gamma1-inner-support-certificate.json','78ee70efa022c13a424a755e7523cb5d9876d795ec285109b51cdea08057afcb'),
 'ops':(K+'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'),
 'C1':(K+'native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'),
 'contract':('lanes/integration/q-old-output-gamma01-independent-review/source-contracts.json','ef8724c6fc44f3f65226d91bc30fd1826aafddf725767b444b89a9e6c2067784'),
 'plan':('lanes/integration/q-old-output-gamma1/next-step-formulas.json','0d4498df43b7be1e0031a3d0ce1fad1053969f46137c26648e9007ca38fa1ec1'),
 'checker':(M+'check-native-library-q218.py','b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'),
 'native_reader':(E+'review_native_implication_transport.py','e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'),
 'native_base':(M+'native-r-only-library-q218.json','3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'),
 'source_audit':(K+'q218-logical-delta-audit.json','a2583eccf6b374f3a90bdde22216e2d537fa88e3efe3bd3b72fb30829b8fcc29')}
inputs={};docs={}
for k,(p,h)in PINS.items():
 raw=(W/p).read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==h;inputs[k]={'path':p,'sha256':h,'bytes':len(raw)}
 if p.endswith('.json'):
  docs[k]=json.loads(raw);assert len(docs[k].get('terms',[]))<50000;inputs[k]['terms']=len(docs[k].get('terms',[]))
ts=[];pool={}
def mk(*r):
 if r not in pool:pool[r]=len(ts);ts.append(r)
 return pool[r]
def num(v):return mk('NUM',v)
F=num(1)
def I(a,b):return mk('I',a,b)
def Q(v,b):return mk('Q',num(v),b)
def N(a):return I(a,F)
def AND(a,b):return N(I(a,N(b)))
def R(a,b):return mk('R',num(a),num(b))
def D(v):return Q(2,I(R(1,2),R(v,2)))
def ED(v,b):return N(Q(v,N(AND(D(v),b))))
def reader(c):
 @lru_cache(None)
 def at(j):
  assert type(j)is int and 0<=j<len(c['terms']);r=c['terms'][j]
  if r[0]=='NUM':assert len(r)==2 and type(r[1])is int and r[1]>=0;return num(r[1])
  assert r[0]in['I','Q','R','E']and len(r)==3 and all(type(i)is int and 0<=i<j for i in r[1:]);return mk(r[0],at(r[1]),at(r[2]))
 return at
rd={k:reader(c)for k,c in docs.items()if 'terms'in c}
def imp(j):assert ts[j][0]=='I';return ts[j][1:]
def both(j):a,f=imp(j);assert f==F;a,b=imp(a);b,f=imp(b);assert f==F;return a,b
def ad(j,v):assert ts[j][0]=='Q'and ts[j][1]==num(v);return imp(ts[j][2])
def exd(j,v):q,f=imp(j);assert f==F and ts[q][0]=='Q'and ts[q][1]==num(v);b,f=imp(ts[q][2]);assert f==F;return both(b)
@lru_cache(None)
def fv(j):
 r=ts[j]
 if r[0]=='NUM':assert j==F;return frozenset()
 if r[0]in['R','E']:return frozenset(ts[k][1]for k in r[1:])
 if r[0]=='I':return fv(r[1])|fv(r[2])
 return fv(r[2])-{ts[r[1]][1]}
# Reconstruct source from the actual original witness ancestry.
c=docs['C1'];cr=next(s for s in c['templates']if s['name']=='c1Coordinates_emptySourceHasTypedUCompositionWitnessFixed')
_,j=imp(rd['C1'](cr['output']));_,j=exd(j,27);typed,_=exd(j,28);_,j=both(typed);_,j=both(j);_,j=both(j);u,_=both(j);assert u==rd['C1'](18676)
_,j=ad(u,40);_,j=ad(j,41);_,j=imp(j);_,j=imp(j);_,j=exd(j,42);_,j=exd(j,43);_,j=both(j);pt,_=both(j);assert pt==rd['C1'](7457)
_,j=ad(pt,17);_,j=ad(j,21);_,j=imp(j);_,p0=imp(j);assert p0==rd['C1'](7385)
_,j=both(p0);gamma,_=both(j);assert gamma==rd['C1'](6649)
d20,j=ad(gamma,20);d12,j=ad(j,12);paramWell,SOURCE=imp(j);d27,A=exd(SOURCE,27);assert(d20,d12,d27)==(D(20),D(12),D(27))
contract=docs['contract']['roots'];B=rd['contract'](contract['Gamma1Target']);assert A==rd['contract'](contract['Gamma1Source'])
FILTER=rd['contract'](contract['Gamma1FilterFixed']);_,x=exd(A,28);_,af=both(x);_,x=exd(B,23);_,bf=both(x);assert af==bf==FILTER
_,x=ad(FILTER,6);_,x=ad(x,7);fwd,rev=both(x);out,cond=imp(fwd);assert imp(rev)==(cond,out);ambient,negparam=both(cond);param,f=imp(negparam);assert f==F and fv(ambient)=={1,6,7,17}and fv(param)=={1,6,7,20}
TARGET=ED(27,B);REQUIRED=I(SOURCE,TARGET);assert SOURCE==ED(27,A)and fv(SOURCE)==fv(TARGET)=={1,17,20}
assert rd['plan'](docs['plan']['roots']['LiftStage1UnderExists27Required'])==REQUIRED
# Reconstruct final target from actual specialization output and preserve exact grammar.
_,h27=imp(rd['specialization'](docs['specialization']['output']));u2,_=imp(h27);assert u2==rd['specialization'](4047)
_,j=ad(u2,40);_,j=ad(j,41);_,j=imp(j);_,j=imp(j);_,j=exd(j,42);_,j=exd(j,43);_,j=both(j);pt2,_=both(j);assert pt2==rd['specialization'](1111)
_,j=ad(pt2,17);_,j=ad(j,20);_,j=imp(j);_,p02=imp(j);assert p02==rd['specialization'](1065);_,j=both(p02);FINAL,_=both(j);assert FINAL==rd['specialization'](329)
assert gamma==rd['contract'](contract['Gamma1FullSourceClause'])and FINAL==rd['contract'](contract['Gamma1FullSpecializedTargetClause'])
@lru_cache(None)
def labels(j):
 r=ts[j]
 if r[0]=='NUM':return frozenset()
 if r[0]in['R','E']:return frozenset(ts[x][1]for x in r[1:])
 if r[0]=='I':return labels(r[1])|labels(r[2])
 return labels(r[2])|{ts[r[1]][1]}
@lru_cache(None)
def sub(j,a,b):
 if a==b or a not in fv(j):return j
 r=ts[j]
 if r[0]in['R','E']:return mk(r[0],*[num(b if ts[x][1]==a else ts[x][1])for x in r[1:]])
 if r[0]=='I':return I(sub(r[1],a,b),sub(r[2],a,b))
 v=ts[r[1]][1];assert v!=a and v!=b;return Q(v,sub(r[2],a,b))
def AD(v,b):return Q(v,I(D(v),b))
O0,O1=SOURCE,TARGET;assert 22 not in labels(B);O2=ED(22,sub(B,27,22))
A3=I(D(12),I(paramWell,O2));assert 21 not in labels(A3);S3=Q(12,A3);T3=Q(21,sub(A3,12,21))
G2=AD(20,S3);G3=AD(20,T3);assert 12 not in labels(ts[G3][2])and Q(12,sub(ts[G3][2],20,12))==FINAL
SOURCE=gamma;TARGET=FINAL;REQUIRED=I(SOURCE,TARGET)
assert all(fv(g)=={1,17}for g in[SOURCE,G2,G3,TARGET])
assert rd['plan'](docs['plan']['roots']['CompleteGamma1Required'])==REQUIRED
NATIVE_EXPORTS={'stage1':'oldOutputGamma1InnerSupport28To23','stage2':'oldOutputGamma1OutputRow27To22','stage3':'oldOutputGamma1ParameterSupport12To21','stage4':'oldOutputGamma1ParameterRow20To12'}
EXPECTED={'stage1':I(A,B),'lift':I(O0,O1),'stage2':I(O1,O2),'stage3':I(S3,T3),'stage4':I(G3,TARGET)}
ops=docs['ops'];OPS_ALLOWED={'composition','k','nativeS','distribution'}
# Actual native semantics and exact files are checked, never acceptance receipts.
setup=[];checker=W/PINS['checker'][0]
for st in ast.parse(checker.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 setup.append(st)
ns={'__file__':str(checker)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(checker),'exec'),ns);native=ns['ns']['replay']
cache={};native_metrics={};linked_metrics={};guard_uses=[];active=set()
LIFT_EXPORT='oldOutputGamma1SupportLiftUnderExists27'
LIFT_PARENT={'stage1':'stage1','ops':'ops'}
DIRECT={'support_lift':'lift','output_row':'stage2','parameter_support':'stage3','parameter_row':'stage4','ops':'ops'}
LIFT_DEFS={'Stage1Source':A,'Stage1Target':B,'RetainedDomain27':D(27),'OriginalOutputExists27':O0,'LiftedOutputExists27':O1,'FullNegativeFilter':FILTER,'OriginalGamma1_6649':gamma,'OriginalParameterWell20_12':paramWell}
def root_consumption(done,name):
 seen=set();todo=[(name,done[name]['endpoint'])]
 while todo:
  n,j=todo.pop()
  if(n,j)in seen:continue
  seen.add((n,j));r=done[n]['proof'][j];a=r['args']
  if r['rule']=='CALL':todo.append((a[0],done[a[0]]['endpoint']))
  elif r['rule']=='MP':todo.extend((n,k)for k in a)
  elif r['rule']=='GEN':todo.append((n,a[1]))
  else:assert r['rule']in['R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218']
 assert sum(n==name for n,j in seen)==len(done[name]['proof'])
 return len(seen)
def prove(k):
 assert time.monotonic()-START<20
 if k in cache:return cache[k]
 assert k not in active;active.add(k);c=docs[k]
 if k=='ops'or k in NATIVE_EXPORTS:
  assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
  if k!='ops':
   assert c['parent_certificate_sha256']==PINS['ops'][1]and c['templates'][:97]==ops['templates']and c['terms'][:len(ops['terms'])]==ops['terms']
   assert len(c['templates'])==98 and c['roots']==[NATIVE_EXPORTS[k]];r=c['templates'][-1]
   assert r['name']==NATIVE_EXPORTS[k]and r['parameters']==r['guards']==[]and rd[k](r['output'])==EXPECTED[k]
   assert all(c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]for a,b in r['disequalities'])
  st=time.monotonic();done,_,_,cnt=native(c)
  native_metrics[k]={'templates':len(done),'rows':sum(len(x['proof'])for x in done.values()),'seconds':time.monotonic()-st,'source_pin':c['source_pin']}
  if k!='ops':native_metrics[k].update(root_rows=len(r['proof']),root_reachable_closure=root_consumption(done,r['name']),literal_guards=len(r['disequalities']))
  cache[k]=done
 else:
  assert k=='lift'and c['format']=='native-old-output-gamma1-exd27-lift-linked-v1'and c['export']==LIFT_EXPORT
  assert c['source_pins']=={x:PINS[x][1]for x in['C1','contract','plan']}
  assert {x:rd[k](v)for x,v in c['definitions'].items()}==LIFT_DEFS
  cache[k]=replay_linked(c,LIFT_PARENT,EXPECTED[k],LIFT_EXPORT)
  linked_metrics[k]={'rows':len(c['proof']),'all_reachable':True,'export':LIFT_EXPORT}
 active.remove(k);return cache[k]
def call_value(k,name,args):
 checked=prove(k);c=docs[k]
 if k=='lift':assert name==LIFT_EXPORT and not args;return checked
 assert name in(OPS_ALLOWED if k=='ops'else{NATIVE_EXPORTS[k]})
 s=checked[name];assert len(args)==len(s['parameters'])and s['guards']==[]
 mapping=dict(zip(s['parameters'],args))
 @lru_cache(None)
 def inst(j):
  if j in mapping:return mapping[j]
  r=c['terms'][j]
  if r[0]=='NUM':return num(r[1])
  assert r[0]in['I','Q','R','E'];return mk(r[0],inst(r[1]),inst(r[2]))
 for a,b in s.get('disequalities',[]):
  a,b=inst(a),inst(b);assert ts[a][0]==ts[b][0]=='NUM'and ts[a][1]!=ts[b][1];guard_uses.append([k,ts[a][1],ts[b][1]])
 return inst(s['output'])
def replay_linked(c,parents,expected,export):
 assert c['export']==export and c['parent_files']=={x:PINS[k][0]for x,k in parents.items()}and c['parent_pins']=={x:PINS[k][1]for x,k in parents.items()}
 at=reader(c);assert at(c['output'])==expected;got=[];deps=[];used=set()
 for j,row in enumerate(c['proof']):
  a=row['args'];rule=row['rule']
  if rule=='CALL':assert row['parent']in parents;v=call_value(parents[row['parent']],row['export'],tuple(at(x)for x in a));dep=[];used.add(row['parent'])
  elif rule=='MP':assert len(a)==2 and all(type(i)is int and 0<=i<j for i in a);x,v=imp(got[a[0]]);assert x==got[a[1]];dep=a
  elif rule=='GEN':assert len(a)==2 and type(a[1])is int and 0<=a[1]<j;z=at(a[0]);assert ts[z][0]=='NUM';v=mk('Q',z,got[a[1]]);dep=[a[1]]
  else:raise AssertionError('unpaid linked rule')
  assert v==at(row['formula']);got.append(v);deps.append(dep)
 end=c['endpoint'];assert type(end)is int and 0<=end<len(got)and got[end]==expected
 seen=set();todo=[end]
 while todo:
  j=todo.pop()
  if j in seen:continue
  seen.add(j);todo.extend(deps[j])
 assert seen==set(range(len(got)))and used==set(parents)
 return got[end]
rows=[]
def add(rule,args,f,**kw):rows.append({'rule':rule,'args':list(args),'formula':f,**kw});return len(rows)-1
def call(parent,name,args=()):return add('CALL',args,call_value(DIRECT[parent],name,tuple(args)),parent=parent,export=name)
def mp(p,q):a,b=imp(rows[p]['formula']);assert a==rows[q]['formula'];return add('MP',[p,q],b)
def gen(v,p):return add('GEN',[num(v),p],Q(v,rows[p]['formula']))
def compose(p,q):a,b=imp(rows[p]['formula']);bb,c=imp(rows[q]['formula']);assert b==bb;return mp(mp(call('ops','composition',[a,b,c]),p),q)
def under(a,p):x,y=imp(rows[p]['formula']);return mp(call('ops','nativeS',[a,x,y]),mp(call('ops','k',[I(x,y),a]),p))
def qlift(v,p):x,y=imp(rows[p]['formula']);return mp(call('ops','distribution',[x,y,num(v)]),gen(v,p))
p=compose(call('support_lift',LIFT_EXPORT),call('output_row',NATIVE_EXPORTS['stage2']));assert rows[p]['formula']==I(O0,O2)
p=under(paramWell,p);p=under(D(12),p);p=qlift(12,p);p=under(D(20),p);p=qlift(20,p);assert rows[p]['formula']==I(SOURCE,G2)
q=call('parameter_support',NATIVE_EXPORTS['stage3']);q=under(D(20),q);q=qlift(20,q);assert rows[q]['formula']==I(G2,G3)
p=compose(p,q);p=compose(p,call('parameter_row',NATIVE_EXPORTS['stage4']));assert rows[p]['formula']==REQUIRED and len(rows)==38
# Every CALL above already recursively checked its actual supplier proof.
serial=[];memo={}
def put(j):
 if j in memo:return memo[j]
 r=ts[j];row=list(r)if r[0]=='NUM'else[r[0],put(r[1]),put(r[2])];memo[j]=len(serial);serial.append(row);return memo[j]
proof=[]
for row in rows:
 q={**row,'formula':put(row['formula'])};a=row['args'];q['args']=[put(i)for i in a]if row['rule']=='CALL'else[put(a[0]),a[1]]if row['rule']=='GEN'else a;proof.append(q)
DEFS={'OriginalGamma1_6649':SOURCE,'SpecializedGamma1_329':TARGET,'OriginalOutputO0':O0,'SupportAlignedOutputO1':O1,'RowAlignedOutputO2':O2,'OutputAlignedGamma1':G2,'ParameterSupportAlignedGamma1':G3,'ParameterSupportStage3Source':S3,'ParameterSupportStage3Target':T3,'RetainedParameterWell20_12':paramWell,'OriginalFullNegativeFilter':FILTER}
EXPORT='oldOutputGamma1C1ToSpecializedC2'
cert={'format':'complete-old-output-gamma1-linked-v1','export':EXPORT,'terms':serial,'parent_files':{x:PINS[k][0]for x,k in DIRECT.items()},'parent_pins':{x:PINS[k][1]for x,k in DIRECT.items()},'source_pins':{x:PINS[x][1]for x in['C1','specialization','contract','plan']},'source_positions':{'original_U':18676,'original_PT':7457,'original_P0':7385,'original_Gamma1':6649,'specialized_U':4047,'specialized_PT':1111,'specialized_P0':1065,'specialized_Gamma1':329},'definitions':{x:put(j)for x,j in DEFS.items()},'proof':proof,'endpoint':p,'output':put(REQUIRED),'scope':'Exact complete old-output Gamma1 clause6649 -> specialized329, retaining full App17 AND NOT parameter App, domains and Well guards. All supplier implications are actual native/linked proofs; no receipt premises. No full P0/PT/U/C1, theory, machine or kernel claim.'}
def check_complete(c):
 assert c['format']==cert['format']and c['source_pins']==cert['source_pins']and c['source_positions']==cert['source_positions'];at=reader(c);assert {k:at(v)for k,v in c['definitions'].items()}==DEFS
 return replay_linked(c,DIRECT,REQUIRED,EXPORT)
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(serial)<50000
file=OUT/'native-old-output-gamma1-complete-linked-certificate.json'
with file.open('xb')as f:f.write(raw)
saved=json.loads(file.read_bytes());check_complete(saved)
negative=[]
def reject(label,fn):
 try:fn()
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError('corruption accepted '+label)
def edit(label,fn):c=copy.deepcopy(saved);fn(c);reject(label,lambda:check_complete(c))
edit('wrong supplier pin',lambda c:c['parent_pins'].__setitem__('parameter_row','0'*64))
edit('missing stage4 supplier',lambda c:c['parent_files'].pop('parameter_row'))
edit('wrong stage3 selector',lambda c:next(r for r in c['proof']if r.get('parent')=='parameter_support').__setitem__('export',NATIVE_EXPORTS['stage1']))
edit('unpaid context rule',lambda c:c['proof'][-1].__setitem__('rule','CONTEXT'))
edit('open assumed premise',lambda c:c['proof'][0].__setitem__('rule','ASSUME'))
edit('future MP',lambda c:next(r for r in c['proof']if r['rule']=='MP')['args'].__setitem__(0,len(c['proof'])))
edit('wrong outer GEN binder',lambda c:next(r for r in c['proof']if r['rule']=='GEN')['args'].__setitem__(0,c['terms'].index(['NUM',1])))
edit('deleted supplier CALL',lambda c:c['proof'].pop(0))
edit('unconditional target329',lambda c:c.__setitem__('output',c['definitions']['SpecializedGamma1_329']))
edit('wrong original clause position',lambda c:c['source_positions'].__setitem__('original_Gamma1',6617))
edit('original Well guard replaced by output filter',lambda c:c['definitions'].__setitem__('RetainedParameterWell20_12',c['definitions']['OriginalFullNegativeFilter']))
bad=copy.deepcopy(docs['stage3']);bad['templates'][-1]['disequalities']=[];reject('actual native stage3 guards omitted',lambda:native(bad))
bad=copy.deepcopy(docs['lift']);bad['proof'][0]['rule']='ALPHA';reject('actual child lift contains unpaid alpha',lambda:replay_linked(bad,LIFT_PARENT,EXPECTED['lift'],LIFT_EXPORT))
assert time.monotonic()-START<25
report={'status':'COMPLETE_OLD_OUTPUT_GAMMA1_PRODUCER_PASS_PENDING_INDEPENDENT_REVIEW','utc':datetime.now(timezone.utc).isoformat(),'generator_sha256':hashlib.sha256(SELF.read_bytes()).hexdigest(),'certificate_sha256':hashlib.sha256(raw).hexdigest(),'inputs':inputs,'export':EXPORT,'source_positions':cert['source_positions'],'free_labels':[1,17],'exact_raw_source_and_target_reconstructed':True,'bytes':len(raw),'terms':len(serial),'linked_rows':len(proof),'all_linked_rows_reachable':True,'native_libraries_replayed':len(native_metrics),'native_metrics':native_metrics,'child_linked_proofs':linked_metrics,'native_literal_guard_instantiations':len(guard_uses),'negative_controls':negative,'total_seconds':time.monotonic()-START,'scope':cert['scope']}
with(OUT/'complete-producer-check.json').open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({k:v for k,v in report.items()if k not in['inputs','native_metrics']},indent=2))
