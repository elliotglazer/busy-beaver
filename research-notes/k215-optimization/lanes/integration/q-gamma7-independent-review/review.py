"""Independent source/statement review. No producer import or native proof replay."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import copy,hashlib,json,time
START=time.monotonic()
W=Path(__file__).resolve().parents[3]
BASE=W/'lanes/integration/q-parameter-well-review/review_parameter_well.py'
D=W/'lanes/integration/q-gamma7-complete'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(BASE)=='fa374c55eb4831e2abda73591a2b4258336acf48903fd86930ff27a7438d853b'
src=BASE.read_text();cut='r=source_check(c);source_negatives=[]';assert src.count(cut)==1
g={'__file__':str(BASE)};exec(compile(src.split(cut)[0],str(BASE),'exec'),g)
# This is the inspected independent source-reader prefix, ending before replay.
ts=g['ts'];mk=g['mk'];num=g['num'];I=g['imp'];Q=g['quant'];F=g['F'];pair=g['pair'];both=g['both'];ad=g['all_d'];ed=g['ex_d'];free=g['free'];sub=g['replace_free'];normal=g['alpha_normal']
N=lambda x:I(x,F)
AND=lambda a,b:N(I(a,N(b)))
ED=lambda v,d,b:N(Q(v,N(AND(d,b))))
AD=lambda v,d,b:Q(v,I(d,b))
R=lambda a,b:mk('R',num(a),num(b))
DOM=lambda row,p:Q(p,I(R(1,p),R(row,p)))
G0=g['conjuncts'](g['common'])[7];G1=g['align_prefix'](G0);ULT=g['conjuncts'](g['mp'][-1])[7]
assert G0==sub(g['at']('canonical',7669),31,26)and ULT==g['at']('fields',1427)
g28,j=ad(G1,28);g29,j=ad(j,29);PW0,C0=pair(j)
e28,j=ad(ULT,28);e29,j=ad(j,29);PW1,C3=pair(j)
# Rename only actual existential binders, with capture-avoiding body substitution.
def rename_ex(j,old,new):
 q,f=pair(j);assert f==F
 v,b=pair(q,'Q');assert v==num(old)
 assert new not in free(j)
 return N(Q(new,sub(b,old,new)))
z=rename_ex(C0,35,30);dr,j=ed(z,30);j=rename_ex(j,36,31);C1=ED(30,dr,j)
ds,wf0=ed(j,31);W0,F0=both(wf0)
er,j=ed(C3,30);es,wf1=ed(j,31);W1,F1=both(wf1)
C2=ED(30,er,ED(31,es,wf0))
EXPECTED={k:globals()[k] for k in ['G0','G1','ULT','PW0','PW1','C0','C1','C2','C3','W0','W1','F0','F1','wf0','wf1','g28','g29','e28','e29','dr','ds','er','es']}
assert (g28,g29,e28,e29,dr,ds,er,es)==tuple(DOM(r,p)for r,p in [(28,34),(29,35),(28,29),(29,30),(30,36),(31,37),(30,31),(31,32)])
assert all(free(v)=={1,26}for v in[G0,G1,ULT])
assert PW0==g['B'] and PW1==g['A']
assert normal(C0)==normal(C1)==normal(C2)==normal(C3)
assert normal(G0)==normal(G1)==normal(ULT)
# Read the expanded App and Well grammar directly. No App is an atomic placeholder.
class Read:
 def neg(self,j):a,b=pair(j);assert b==F;return a
 def iff(self,j):a,b=both(j);x,y=pair(a);assert pair(b)==(y,x);return x,y
 def q(self,j):v,b=pair(j,'Q');assert ts[v][0]=='NUM';return ts[v][1],b
 def atom(self,j,a,b):assert ts[j]==('R',num(a),num(b))
 def dom(self,j,r):p,b=self.q(j);assert p not in(1,r);a,b=pair(b);self.atom(a,1,p);self.atom(b,r,p)
 def alld(self,j):v,b=self.q(j);d,b=pair(b);self.dom(d,v);return v,b
 def exd(self,j):v,b=self.q(self.neg(j));d,b=both(self.neg(b));self.dom(d,v);return v,b
 def nb(self,j,x,y):
  a,b=both(j);p,a=self.q(a);q,b=self.q(b);assert p==q==4096 and p not in(x,y)
  u,v=self.iff(a);self.atom(u,x,p);self.atom(v,y,p)
  u,v=self.iff(b);self.atom(u,p,x);self.atom(v,p,y)
 def sing(self,j,x,s):v,b=self.alld(j);assert v not in(1,x,s);a,b=self.iff(b);self.atom(a,s,v);self.nb(b,v,x)
 def dbl(self,j,x,y,s):
  v,b=self.alld(j);assert v not in(1,x,y,s);a,b=self.iff(b);self.atom(a,s,v);a,b=pair(b);self.nb(self.neg(a),v,x);self.nb(b,v,y)
 def pair(self,j,x,y,p):
  s,j=self.exd(j);t,j=self.exd(j);assert s!=t and not({s,t}&{1,x,y,p})
  a,b=both(j);b,c=both(b);self.sing(a,x,s);self.dbl(b,x,y,t);self.dbl(c,s,t,p)
 def app(self,j,r,x,y):
  p,b=self.exd(j);assert p not in(1,r,x,y);a,b=both(b);self.atom(a,r,p);self.pair(b,x,y,p)
 def well(self,j,r,s):
  p,b=self.alld(j);x,b=self.alld(b);y,b=self.alld(b);assert len({1,r,s,p,x,y})==6
  a,b=pair(b);a,c=both(a);self.atom(a,r,p);self.pair(c,x,y,p);a,b=both(b);self.atom(a,s,x);self.atom(b,s,y)
 def filter(self,j,x,y):
  xx,b=self.alld(j);yy,b=self.alld(b);assert(xx,yy)==(x,y)
  out,condition=self.iff(b);src,param=both(condition)
  self.app(out,30,x,y);self.app(src,26,x,y);self.app(param,28,y,y)
  return [out,src,param]
rd=Read();rd.well(PW0,28,29);rd.well(PW1,28,29);rd.well(W0,30,31);rd.well(W1,30,31)
apps0=rd.filter(F0,37,38);apps1=rd.filter(F1,32,33)
# Every semantic input is pinned; historical descriptions are not premises.
SEM=W/'lanes/equality-seed/full-q/concrete-interpretation'
for f,pin in g['data']['canonical']['sources'].items():assert sha(SEM/f)==pin
PINS={
 'complete':('native-gamma7-complete-linked-certificate.json','824ef393ed6911fd86f76472f13cda1b3e79f508b0c622ea5e622a1de6b87686'),
 'outer':('native-gamma7-outer-certificate.json','4078b3af35a5e8571e8c1baae31b1021b4964e08cb994dc4f3b6546975671b1e'),
 'witness':('native-gamma7-witness-certificate.json','ee10c734f49a9f4ec7a0756a65de3a17f8f033967031cf7b951cd64970da4910'),
 'filter':('native-gamma7-filter-certificate.json','0912bfe2563086d5fe73dbfde4ed05b722c85b25e373aa3f700dc376e7e0a68a')}
inputs={};docs={}
for key,(name,pin)in PINS.items():
 p=D/name;raw=p.read_bytes();assert len(raw)<3*1048576 and sha(p)==pin
 c=json.loads(raw);assert len(c['terms'])<50000
 inputs[key]={'path':str(p.relative_to(W)),'sha256':pin,'bytes':len(raw),'terms':len(c['terms'])};docs[key]=c
# Import reached source terms only; no native proof formula trees are expanded.
def reader(c):
 @lru_cache(None)
 def at(j):
  a=c['terms'][j]
  if a[0]=='NUM':return num(a[1])
  assert a[0]in('I','Q','R','E')and all(type(n)is int and 0<=n<j for n in a[1:])
  return mk(a[0],at(a[1]),at(a[2]))
 return at
positions={'clause_index':7,'original_gamma7':7669,'target_gamma7':1427,'original_p0':8078,'target_p0':1836,'whole_p0_substitution':[31,26]}
sourcepins={'canonical_X0':g['PINS']['canonical'][1],'intermediate_U':g['PINS']['whole_u'][1],'field_intake':g['PINS']['fields'][1]}
def check_complete(c):
 at=reader(c)
 assert c['export']=='canonicalInputPGamma7ToIntermediate'
 assert c['source_positions']==positions and c['source_pins']==sourcepins
 assert {k:at(v)for k,v in c['definitions'].items()}==EXPECTED
 assert at(c['output'])==I(G0,ULT)
 assert at(c['proof'][c['endpoint']]['formula'])==I(G0,ULT)
 assert c['parent_pins']['witness']==PINS['witness'][1]and c['parent_pins']['filter']==PINS['filter'][1]
 return at
check_complete(docs['complete'])
subset={k:v for k,v in EXPECTED.items() if k not in ['wf0','wf1','g28','g29','e28','e29','dr','ds','er','es']}
for key,ant,con in [('outer',G0,G1),('witness',C0,C1),('filter',F0,F1)]:
 c=docs[key];at=reader(c)
 assert {k:at(v)for k,v in c['definitions'].items()}==subset
 r=c['templates'][-1];assert len(c['templates'])==98 and c['templates'][:97]==g['par']['templates']
 assert not r['parameters'] and not r['guards'] and at(r['output'])==I(ant,con)
 names={'outer':'canonicalInputPGamma7OuterParametersTo28_29','witness':'canonicalInputPGamma7InnerWitnessesTo30_31','filter':'canonicalInputPGamma7RetainedFilterToIntermediateFilter'}
 assert r['name']==names[key] and c['roots']==[names[key]]
 assert c['canonical_X0_pin']==sourcepins['canonical_X0'] and c['source_U_pin']==sourcepins['intermediate_U'] and c['field_intake_pin']==sourcepins['field_intake']

 assert all(c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]for a,b in r['disequalities'])
# Independently confirm exact reuse of the separate output-Well theorem.
op=W/'lanes/equality-seed/full-q-n-calculus/native-canonical-u-input-p-gamma5-well-certificate.json'
assert sha(op)=='efc3fc85bab02ec7bebf994323d16122f2e8fc50ac7f418cedf74dff7b7daeca'
oc=json.loads(op.read_bytes());assert reader(oc)(oc['templates'][-1]['output'])==I(W0,W1)
# Source-corruption controls do not replay or claim validity of any native proof.
neg=[]
for label,edit in [
 ('wrong original clause',lambda c:c['source_positions'].__setitem__('original_gamma7',7603)),
 ('wrong target clause',lambda c:c['source_positions'].__setitem__('target_gamma7',1361)),
 ('missing parameter Well condition',lambda c:c['definitions'].__setitem__('PW0',c['definitions']['C0'])),
 ('swapped parameter-Well polarity',lambda c:c['definitions'].__setitem__('PW1',c['definitions']['PW0'])),
 ('unconditional target',lambda c:c.__setitem__('output',c['definitions']['ULT'])),
 ('wrong output witnesses',lambda c:c['definitions'].__setitem__('C1',c['definitions']['C0'])),
 ('unconverted filter',lambda c:c['definitions'].__setitem__('F1',c['definitions']['F0']))]:
 c=copy.deepcopy(docs['complete']);edit(c)
 try:check_complete(c)
 except(AssertionError,KeyError,ValueError,TypeError,IndexError):neg.append(label)
 else:raise AssertionError(('source corruption accepted',label))
# The expanded source-row App must not be accepted in the parameter slot.
try:rd.app(apps1[1],28,33,33)
except AssertionError:neg.append('source App substituted for parameter App')
else:raise AssertionError('wrong App operand accepted')

# Distinguish this clause from Gamma6 x,x at the actual expanded source.
_,pos=g['all_d'](g['conjuncts'](g['mp'][-1])[6],28);_,pos=g['all_d'](pos,29);_,pos=pair(pos)
_,pos=ed(pos,30);_,pos=ed(pos,31);_,pos=both(pos)
try:rd.filter(pos,32,33)
except AssertionError:neg.append('Gamma6 x,x filter substituted for Gamma7 y,y filter')
else:raise AssertionError('Gamma6 x,x filter accepted')

# NATIVE_REVIEW_APPEND
import ast
from collections import Counter
M=W/'lanes/logical-basis/bb195-metatheory';E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';QM=W/'lanes/q-machine/viable-alternative'
NPINS={k:(D/name,pin)for k,(name,pin)in PINS.items()if k!='complete'}
NPINS.update({
 'parameter_well':(E/'native-canonical-u-input-p-gamma01-parameter-well-certificate.json','3a4b63abe90d905b1e22065bd956d9ad968142dd45959f5b1f9e178ec386a375'),
 'output_well':(E/'native-canonical-u-input-p-gamma5-well-certificate.json','efc3fc85bab02ec7bebf994323d16122f2e8fc50ac7f418cedf74dff7b7daeca'),
 'domain':(QM/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
 'ops':(K/'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c')})
P={};native_inputs={}
for key,(p,pin)in NPINS.items():
 raw=p.read_bytes();assert len(raw)<3*1048576 and sha(p)==pin
 c=P[key]=json.loads(raw);assert len(c['terms'])<50000
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 native_inputs[key]={'path':str(p.relative_to(W)).replace('\\','/'),'sha256':pin,'bytes':len(raw),'terms':len(c['terms'])}
for key,c in P.items():
 if key not in ('domain','ops'):
  assert len(c['templates'])==98 and c['templates'][:97]==P['ops']['templates']and c['terms'][:len(P['ops']['terms'])]==P['ops']['terms']
CHECKER=M/'check-native-library-q218.py'
assert sha(CHECKER)=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
setup=[]
for stmt in ast.parse(CHECKER.read_text()).body:
 if isinstance(stmt,ast.Assign)and isinstance(stmt.targets[0],ast.Tuple):break
 setup.append(stmt)
env={'__file__':str(CHECKER)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(CHECKER),'exec'),env)
replay=env['ns']['replay'];proved={};metrics={}
for key,c in P.items():
 t=time.monotonic();done,sz,depths,counts=replay(c)
 assert not counts.get('CODE_ALIAS_R00',0)
 proved[key]=done;metrics[key]={'templates':len(done),'seconds':time.monotonic()-t}
 assert time.monotonic()-START<20
names={k:P[k]['roots'][0]for k in P if k not in ('domain','ops')}
allowed={k:{v}for k,v in names.items()}
allowed.update(domain={'domainFreshToProbe2','domainProbe2ToFresh'},ops={'composition','k','nativeS','distribution'})
def instantiate(key,name,actual):
 assert key in proved and name in allowed[key]
 c=P[key];r=proved[key][name];assert not r['guards']and len(actual)==len(r['parameters'])
 mapping=dict(zip(r['parameters'],actual))
 @lru_cache(None)
 def visit(j):
  if j in mapping:return mapping[j]
  t=c['terms'][j];assert t[0]in('NUM','I','Q','R','E')
  return mk(*t)if t[0]=='NUM'else mk(t[0],visit(t[1]),visit(t[2]))
 for a,b in r['disequalities']:
  a,b=ts[visit(a)],ts[visit(b)];assert a[0]==b[0]=='NUM'and a[1]!=b[1]
 return visit(r['output'])
for key,a,b in [('outer',G0,G1),('witness',C0,C1),('filter',F0,F1),('parameter_well',PW1,PW0),('output_well',W0,W1)]:
 assert instantiate(key,names[key],[])==I(a,b)
cert=docs['complete']
def verify(c):
 check_complete(c)
 assert c['format']=='complete-canonical-input-p-gamma7-linked-v1'
 assert c['parent_pins']=={k:v[1]for k,v in NPINS.items()}
 assert c['parent_files']=={k:v['path']for k,v in native_inputs.items()}
 assert len(c['terms'])<50000 and not any(t[0]=='VAR'for t in c['terms'])
 cm=g['load_dag'](c)
 def ref(i):assert type(i)is int and 0<=i<len(cm);return cm[i]
 rows=[];deps=[];calls={};gen=[]
 for j,row in enumerate(c['proof']):
  rule,args=row['rule'],row['args']
  if rule=='CALL':
   v=instantiate(row['parent'],row['export'],[ref(a)for a in args]);deps.append([]);calls[j]=(row['parent'],row['export'])
  elif rule=='MP':
   assert len(args)==2 and all(type(i)is int and 0<=i<j for i in args)
   a,v=pair(rows[args[0]]);assert a==rows[args[1]];deps.append(args)
  else:
   assert rule=='GEN'and len(args)==2
   z,i=args;assert type(i)is int and 0<=i<j
   q=ref(z);assert ts[q][0]=='NUM'and type(ts[q][1])is int and ts[q][1]>0
   v=mk('Q',q,rows[i]);deps.append([i]);gen.append(ts[q][1])
  assert v==ref(row['formula']);rows.append(v)
 assert c['endpoint']==len(rows)-1 and rows[-1]==ref(c['output'])==I(G0,ULT)
 assert gen==[31,30,31,30,29,28]
 reached=set();todo=[c['endpoint']]
 while todo:
  i=todo.pop()
  if i in reached:continue
  reached.add(i);todo.extend(deps[i])
 assert len(reached)==len(rows)
 used={calls[i]for i in reached if i in calls}
 assert {k for k,n in used}==set(NPINS)
 return reached,used
reached,used=verify(cert)
native_reached=set();primitive=Counter();todo=[(k,n,proved[k][n]['endpoint'])for k,n in used]
while todo:
 k,n,j=todo.pop()
 if(k,n,j)in native_reached:continue
 native_reached.add((k,n,j));r=proved[k][n]['proof'][j];rule,args=r['rule'],r['args']
 if rule=='CALL':todo.append((k,args[0],proved[k][args[0]]['endpoint']))
 elif rule=='MP':todo.extend((k,n,i)for i in args)
 elif rule=='GEN':todo.append((k,n,args[1]))
 else:primitive[rule]+=1
assert not(set(primitive)-{'R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218'})
native_neg=[]
def reject(label,edit):
 c=copy.deepcopy(cert);edit(c)
 try:verify(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):native_neg.append(label)
 else:raise AssertionError(('linked corruption accepted',label))
reject('forged native parent',lambda c:c['parent_pins'].__setitem__('filter','0'*64))
reject('unproved SUBST rule',lambda c:c['proof'][0].__setitem__('rule','SUBST'))
mi=next(i for i,r in enumerate(cert['proof'])if r['rule']=='MP');gi=next(i for i,r in enumerate(cert['proof'])if r['rule']=='GEN')
reject('future MP premise',lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
reject('reversed MP premises',lambda c:c['proof'][mi]['args'].reverse())
reject('future GEN premise',lambda c:c['proof'][gi]['args'].__setitem__(1,gi))
reject('nonnumeric GEN binder',lambda c:c['proof'][gi]['args'].__setitem__(0,c['definitions']['C0']))
wi=next(i for i,r in enumerate(cert['proof'])if r.get('parent')=='output_well')
reject('unrelated proved export',lambda c:c['proof'][wi].update(parent='filter',export=names['filter']))
for key in ('outer','witness','filter'):
 bad=copy.deepcopy(P[key]);bad['templates'][-1]['disequalities'].pop(0)
 try:replay(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):native_neg.append(key+' actual required native guard removed')
 else:raise AssertionError(('native corruption accepted',key))
assert time.monotonic()-START<25
out={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_GAMMA7_SOURCE_NATIVE_CONSUMPTION_PASS','reviewer_sha256':sha(Path(__file__)),'independent_source_reader_sha256':sha(BASE),'native_checker_sha256':sha(CHECKER),'certificate_sha256':PINS['complete'][1],'source_pins':sourcepins,'positions':positions,'source_chain':'C1 root9457 -> U9325 -> inputP8084 -> P0_8078 -> whole31-to26 substitution -> eighth conjunct7669; intermediate wholeU -> inputP -> P0_1836 -> eighth conjunct1427','full_definitions_compared':list(EXPECTED),'free_labels':[1,26],'same_output_witnesses':[30,31],'source_members':[37,38],'target_members':[32,33],'filter':'App(output30,x,y) iff App(source26,x,y) AND App(parameter28,y,y)','expanded_App_grammar_checks':6,'expanded_Well_grammar_checks':4,'all_parameter_and_witness_domain_probes_checked':True,'native_parent_inputs':native_inputs,'native_replays':metrics,'linked_rows':len(cert['proof']),'reachable_linked_rows':len(reached),'reachable_native_rows':len(native_reached),'reachable_native_primitive_counts':dict(primitive),'consumed_exports':sorted([list(x)for x in used]),'source_negative_controls':neg,'native_and_linked_negative_controls':native_neg,'bytes':inputs['complete']['bytes'],'terms':len(cert['terms']),'seconds':time.monotonic()-START,'scope':'One complete canonical Gamma7 clause under the pinned native Q218 rules. No whole P0/P/U/X0, literal-machine or Lean/Rocq theorem.','documentation_note':'The three new component meaning fields retain inherited Nb100/Nb4096 wording; exact roots, source positions, formulas and scope identify Gamma7 correctly.'}
p=Path(__file__).with_name('review.json');assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:out[k]for k in ['status','certificate_sha256','linked_rows','reachable_linked_rows','reachable_native_rows','source_negative_controls','native_and_linked_negative_controls','seconds','scope']},indent=2))
