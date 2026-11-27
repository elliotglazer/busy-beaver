"""Paid linked ExistsD27 lift of the actual native Gamma0 stage1 certificate."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
PRIOR_SECONDS=5.0;START=time.monotonic();SELF=Path(__file__).resolve();OUT=SELF.parent;W=OUT.parents[2]
K='lanes/k-schema/viable-alternative/';E='lanes/equality-seed/full-q-n-calculus/';M='lanes/logical-basis/bb195-metatheory/'
PINS={
 'stage1':('lanes/integration/q-old-output-gamma0/native-old-output-gamma0-support28-to23-certificate.json','77a0897c41f865f296822738b47eea7c069c1c460abe6b1b1459dfc99f62ff07'),
 'ops':(K+'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'),
 'C1':(K+'native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'),
 'contract':('lanes/integration/q-old-output-gamma01-independent-review/source-contracts.json','ef8724c6fc44f3f65226d91bc30fd1826aafddf725767b444b89a9e6c2067784'),
 'plan':('lanes/integration/q-old-output-pt-source-review/required-formulas.json','31f0e9daef2cb95590c6ba9259dd550bb272b8bd023bf28428ee2e7a46145168'),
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
def AD(v,b):return Q(v,I(D(v),b))
def IFF(a,b):return AND(I(a,b),I(b,a))
def NB(x,y):return AND(Q(100,IFF(R(x,100),R(y,100))),Q(100,IFF(R(100,x),R(100,y))))
def SING(x,s):return AD(10,IFF(R(s,10),NB(10,x)))
def DOUBLE(x,y,s):return AD(10,IFF(R(s,10),I(N(NB(10,x)),NB(10,y))))
def PAIR(x,y,p):return ED(8,ED(9,AND(SING(x,8),AND(DOUBLE(x,y,9),DOUBLE(8,9,p)))))
def APP(row,x,y):return ED(5,AND(R(row,5),PAIR(x,y,5)))
def WELL(row,support):return AD(5,AD(6,AD(7,I(AND(R(row,5),PAIR(6,7,5)),AND(R(support,6),R(support,7))))))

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
gamma,_=both(p0);assert gamma==rd['C1'](6617)
d20,j=ad(gamma,20);d12,j=ad(j,12);paramWell,SOURCE=imp(j);d27,A=exd(SOURCE,27);assert(d20,d12,d27)==(D(20),D(12),D(27))
contract=docs['contract']['roots'];B=rd['contract'](contract['Gamma0Target']);assert A==rd['contract'](contract['Gamma0Source'])
FILTER=rd['contract'](contract['Gamma0FilterFixed']);_,x=exd(A,28);_,af=both(x);_,x=exd(B,23);_,bf=both(x);assert af==bf==FILTER
_,x=ad(FILTER,6);_,x=ad(x,7);fwd,rev=both(x);out,cond=imp(fwd);assert imp(rev)==(cond,out);ambient,param=both(cond);assert fv(ambient)=={1,6,7,17}and fv(param)=={1,6,7,20}
assert FILTER==AD(6,AD(7,IFF(APP(27,6,7),AND(APP(17,6,7),APP(20,6,7)))))
assert paramWell==WELL(20,12) and A==ED(28,AND(WELL(27,28),FILTER)) and B==ED(23,AND(WELL(27,23),FILTER))
TARGET=ED(27,B);REQUIRED=I(SOURCE,TARGET);assert SOURCE==ED(27,A)and fv(SOURCE)==fv(TARGET)=={1,17,20}
assert TARGET==rd['plan'](docs['plan']['roots']['Gamma0Stage2Source']) and gamma==rd['plan'](docs['plan']['roots']['Gamma0Source'])
stage=docs['stage1'];ops=docs['ops'];ROOT_NAME='oldOutputGamma0InnerSupport28To23'
assert stage['roots']==[ROOT_NAME]and stage['templates'][:97]==ops['templates']and stage['terms'][:len(ops['terms'])]==ops['terms']
assert stage['parent_certificate_sha256']==PINS['ops'][1]and stage['source_pin']==ops['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
sr=stage['templates'][-1];assert sr['name']==ROOT_NAME and sr['parameters']==sr['guards']==[]and rd['stage1'](sr['output'])==I(A,B)
assert all(stage['terms'][a][0]==stage['terms'][b][0]=='NUM'and stage['terms'][a][1]!=stage['terms'][b][1]for a,b in sr['disequalities'])
# Replay actual native dependency. Ops are replayed as the exact inherited97-template prefix.
setup=[];checker=W/PINS['checker'][0]
for st in ast.parse(checker.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 setup.append(st)
ns={'__file__':str(checker)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(checker),'exec'),ns);native=ns['ns']['replay']
nt=time.monotonic();done,_,_,native_counts=native(stage);native_seconds=time.monotonic()-nt;assert len(done)==98
allowed={'stage1':{ROOT_NAME},'ops':{'composition','k','nativeS','distribution'}}
guards=[]
def native_call(parent,name,args):
 assert parent in allowed and name in allowed[parent]
 c=stage if parent=='stage1'else ops;s=done[name];assert s in c['templates']and len(args)==len(s['parameters'])and s['guards']==[]
 mapping=dict(zip(s['parameters'],args))
 @lru_cache(None)
 def inst(j):
  if j in mapping:return mapping[j]
  r=c['terms'][j]
  if r[0]=='NUM':return num(r[1])
  assert r[0]in['I','Q','R','E'];return mk(r[0],inst(r[1]),inst(r[2]))
 for a,b in s.get('disequalities',[]):
  a,b=inst(a),inst(b);assert ts[a][0]==ts[b][0]=='NUM'and ts[a][1]!=ts[b][1];guards.append([ts[a][1],ts[b][1]])
 return inst(s['output'])
rows=[]
def add(rule,args,formula,**kw):rows.append({'rule':rule,'args':list(args),'formula':formula,**kw});return len(rows)-1
def call(parent,name,args=()):return add('CALL',args,native_call(parent,name,tuple(args)),parent=parent,export=name)
def mp(p,q):a,b=imp(rows[p]['formula']);assert a==rows[q]['formula'];return add('MP',[p,q],b)
def gen(v,p):return add('GEN',[num(v),p],Q(v,rows[p]['formula']))
def contra(p):a,b=imp(rows[p]['formula']);return mp(call('ops','composition',[a,b,F]),p)
def under(a,p):
 x,y=imp(rows[p]['formula']);return mp(call('ops','nativeS',[a,x,y]),mp(call('ops','k',[I(x,y),a]),p))
def right_and(a,p):return contra(under(a,contra(p)))
def qlift(v,p):a,b=imp(rows[p]['formula']);return mp(call('ops','distribution',[a,b,num(v)]),gen(v,p))
def elift(v,p):return contra(qlift(v,contra(p)))
p=call('stage1',ROOT_NAME);p=right_and(D(27),p);assert rows[p]['formula']==I(AND(D(27),A),AND(D(27),B))
end=elift(27,p);assert rows[end]['formula']==REQUIRED and len(rows)==16
# Compact linked output refers to actual saved native proofs; no assumption or receipt parent.
saved_terms=[];indices={}
def put(j):
 if j in indices:return indices[j]
 r=ts[j];row=list(r)if r[0]=='NUM'else[r[0],put(r[1]),put(r[2])];indices[j]=len(saved_terms);saved_terms.append(row);return indices[j]
proof=[]
for row in rows:
 q={**row,'formula':put(row['formula'])};q['args']=[put(a)for a in row['args']]if row['rule']=='CALL'else[put(row['args'][0]),row['args'][1]]if row['rule']=='GEN'else row['args'];proof.append(q)
DEFS={'Stage1Source':A,'Stage1Target':B,'RetainedDomain27':D(27),'OriginalOutputExists27':SOURCE,'LiftedOutputExists27':TARGET,'FullPositiveFilter':FILTER,'OriginalGamma0_6617':gamma,'OriginalParameterWell20_12':paramWell}
cert={'format':'native-old-output-gamma0-exd27-lift-linked-v1','export':'oldOutputGamma0SupportLiftUnderExists27','terms':saved_terms,'parent_files':{k:PINS[k][0]for k in['stage1','ops']},'parent_pins':{k:PINS[k][1]for k in['stage1','ops']},'source_pins':{k:PINS[k][1]for k in['C1','contract','plan']},'source_positions':{'original_U':18676,'output_PT':7457,'P0':7385,'Gamma0':6617},'definitions':{k:put(v)for k,v in DEFS.items()},'proof':proof,'endpoint':end,'output':put(REQUIRED),'scope':'Paid ExD27 context lift of the actual Gamma0 inner support28->23 certificate. Domain27, Well and full App17 AND App20 filter retained. No original parameter-context lift, stage2 consumption, full Gamma0 or wider claim.'}
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(saved_terms)<50000
# Saved-format replay; actual parents were recursively checked above.
def check(c):
 assert c['format']==cert['format']and c['export']==cert['export']and c['parent_files']==cert['parent_files']and c['parent_pins']==cert['parent_pins']and c['source_pins']==cert['source_pins']and c['source_positions']==cert['source_positions']
 r=reader(c);assert {k:r(v)for k,v in c['definitions'].items()}==DEFS and r(c['output'])==REQUIRED
 got=[];deps=[];calls=[]
 for j,row in enumerate(c['proof']):
  a=row['args'];rule=row['rule']
  if rule=='CALL':v=native_call(row['parent'],row['export'],tuple(r(x)for x in a));dep=[];calls.append((row['parent'],row['export']))
  elif rule=='MP':
   assert len(a)==2 and all(type(i)is int and 0<=i<j for i in a);x,v=imp(got[a[0]]);assert x==got[a[1]];dep=a
  elif rule=='GEN':
   assert len(a)==2 and type(a[1])is int and 0<=a[1]<j;z=r(a[0]);assert ts[z][0]=='NUM';v=mk('Q',z,got[a[1]]);dep=[a[1]]
  else:raise AssertionError('unpaid linked rule')
  assert v==r(row['formula']);got.append(v);deps.append(dep)
 end=c['endpoint'];assert type(end)is int and 0<=end<len(got)and got[end]==REQUIRED
 seen=set();todo=[end]
 while todo:
  i=todo.pop()
  if i in seen:continue
  seen.add(i);todo.extend(deps[i])
 assert seen==set(range(len(got)))and('stage1',ROOT_NAME)in calls
 return calls
file=OUT/'native-old-output-gamma0-exd27-lift-linked-certificate.json'
if file.exists():assert file.read_bytes()==raw
else:
 with file.open('xb')as f:f.write(raw)
saved=json.loads(file.read_bytes());calls=check(saved)
# Native dependency closure from every actually consumed parent export.
seen=set();todo=[(name,done[name]['endpoint'])for parent,name in calls]
while todo:
 name,j=todo.pop()
 if(name,j)in seen:continue
 seen.add((name,j));r=done[name]['proof'][j];a=r['args']
 if r['rule']=='CALL':todo.append((a[0],done[a[0]]['endpoint']))
 elif r['rule']=='MP':todo.extend((name,k)for k in a)
 elif r['rule']=='GEN':todo.append((name,a[1]))
assert sum(n==ROOT_NAME for n,j in seen)==len(sr['proof'])
negative=[]
def reject(label,fn):
 try:fn()
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError('corruption accepted '+label)
def edit(label,fn):c=copy.deepcopy(saved);fn(c);reject(label,lambda:check(c))
edit('wrong stage1 parent hash',lambda c:c['parent_pins'].__setitem__('stage1','0'*64))
edit('bad stage1 selector',lambda c:c['proof'][0].__setitem__('export','oldOutputGamma0OutputRow27To22'))
edit('unpaid EX_MAP rule',lambda c:c['proof'][-1].__setitem__('rule','EX_MAP'))
edit('unpaid ASSUME rule',lambda c:c['proof'][0].__setitem__('rule','ASSUME'))
edit('future MP row',lambda c:next(r for r in c['proof']if r['rule']=='MP')['args'].__setitem__(0,len(c['proof'])))
edit('wrong GEN binder',lambda c:next(r for r in c['proof']if r['rule']=='GEN')['args'].__setitem__(0,c['terms'].index(['NUM',1])))
edit('removed supplier row',lambda c:c['proof'].pop(0))
edit('domain omitted from source identity',lambda c:c['definitions'].__setitem__('OriginalOutputExists27',c['definitions']['Stage1Source']))
def change_to_negative_filter(c):
 localpool={tuple(r):j for j,r in enumerate(c['terms'])}
 @lru_cache(None)
 def write(j):
  r=ts[j];key=tuple(r)if r[0]=='NUM'else(r[0],write(r[1]),write(r[2]))
  if key not in localpool:localpool[key]=len(c['terms']);c['terms'].append(list(key))
  return localpool[key]
 negative_filter=rd['contract'](contract['Gamma1FilterFixed']);assert negative_filter!=FILTER
 c['definitions']['FullPositiveFilter']=write(negative_filter)
edit('literal negative Gamma1 replaces positive Gamma0',change_to_negative_filter)
edit('unconditional output',lambda c:c.__setitem__('output',c['definitions']['LiftedOutputExists27']))
bad=copy.deepcopy(stage);bad['templates'][-1]['disequalities']=[];reject('actual native stage1 guards omitted',lambda:native(bad))
bad=copy.deepcopy(stage);bad['templates'][-1]['proof'][0]['rule']='ALPHA';reject('native parent unpaid alpha',lambda:native(bad))
assert PRIOR_SECONDS+time.monotonic()-START<25
report={'status':'NATIVE_GAMMA0_EXD27_LIFT_PRODUCER_PASS_PENDING_INDEPENDENT_REVIEW','utc':datetime.now(timezone.utc).isoformat(),'generator_sha256':hashlib.sha256(SELF.read_bytes()).hexdigest(),'certificate_sha256':hashlib.sha256(raw).hexdigest(),'inputs':inputs,'export':cert['export'],'source_free_labels':[1,17,20],'exact_raw_source_reconstructed':True,'full_positive_filter_retained':True,'bytes':len(raw),'terms':len(saved_terms),'linked_rows':len(proof),'all_linked_rows_reachable':True,'native_templates_replayed':len(done),'native_rows_replayed':sum(len(s['proof'])for s in done.values()),'native_reachable_closure_rows':len(seen),'stage1_rows_consumed':len(sr['proof']),'native_parent_literal_guards':len(sr['disequalities']),'native_replay_seconds':native_seconds,'negative_controls':negative,'total_seconds':time.monotonic()-START,'aggregate_bounded_seconds':PRIOR_SECONDS+time.monotonic()-START,'preparation_allowance_seconds':PRIOR_SECONDS,'actual_parent_calls':calls,'scope':cert['scope']}
with(OUT/'exd27-lift-producer-check.json').open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({k:v for k,v in report.items()if k not in['inputs','actual_parent_calls']},indent=2))
