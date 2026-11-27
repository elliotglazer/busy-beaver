"""Independent root audit of the exact complete canonical Gamma6 implication."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime, timezone
import ast, copy, hashlib, json, time
START=time.monotonic()
W=Path(__file__).resolve().parents[3]
D=W/'lanes/integration/q-gamma6-complete'
E=W/'lanes/equality-seed/full-q-n-calculus'
K=W/'lanes/k-schema/viable-alternative'
M=W/'lanes/logical-basis/bb195-metatheory'
QM=W/'lanes/q-machine/viable-alternative'
SELF=Path(__file__)
OUT=SELF.with_suffix('.json')
assert not OUT.exists()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
BASE=W/'lanes/integration/q-parameter-well-review/review_parameter_well.py'
assert sha(BASE)=='fa374c55eb4831e2abda73591a2b4258336acf48903fd86930ff27a7438d853b'
text=BASE.read_text();cut='r=source_check(c);source_negatives=[]'
assert text.count(cut)==1
g={'__file__':str(BASE)}
exec(compile(text.split(cut)[0],str(BASE),'exec'),g)
# Only the prior independent source reader ran. No Gamma6 producer is imported.
ts,mk,num,I,Q,split,all_d,both,sub,free=[g[n]for n in ['ts','mk','num','imp','quant','pair','all_d','both','replace_free','free']]
F=g['F']
NEG=lambda a:I(a,F)
AND=lambda a,b:NEG(I(a,NEG(b)))
EX=lambda v,a:NEG(Q(v,NEG(a)))
def exbody(j,v):
 q,f=split(j);assert f==F
 z,nb=split(q,'Q');assert z==num(v)
 b,f=split(nb);assert f==F
 return b
def domain(row,probe):return Q(probe,I(mk('R',num(1),num(probe)),mk('R',num(row),num(probe))))
G0=g['conjuncts'](g['common'])[6]
ULT=g['conjuncts'](g['mp'][-1])[6]
assert G0==sub(g['at']('canonical',7603),31,26)
assert ULT==g['at']('fields',1361)
G1=g['align_prefix'](G0)
g28,z=all_d(G1,28);g29,z=all_d(z,29);PW0,C0=split(z)
e28,z=all_d(ULT,28);e29,z=all_d(z,29);PW1,C3=split(z)
# Rename the two bound witnesses at their binders, with capture-safe syntax substitution.
body30=sub(exbody(C0,35),35,30)
dr,inner=both(body30)
body31=sub(exbody(inner,36),36,31)
C1=EX(30,AND(dr,EX(31,body31)))
dr,inner=both(exbody(C1,30));ds,wf0=both(exbody(inner,31));W0,F0=both(wf0)
er,inner=both(exbody(C3,30));es,wf1=both(exbody(inner,31));W1,F1=both(wf1)
C2=EX(30,AND(er,EX(31,AND(es,wf0))))
assert [g28,g29,e28,e29,dr,ds,er,es]==[domain(*v)for v in [(28,34),(29,35),(28,29),(29,30),(30,36),(31,37),(30,31),(31,32)]]
assert free(G0)==free(G1)==free(ULT)=={1,26}
assert all(free(v)=={1,26,28}for v in [C0,C1,C2,C3])
assert free(PW0)==free(PW1)=={1,28,29}
assert free(F0)==free(F1)=={1,26,28,30}
assert g['alpha_normal'](C0)==g['alpha_normal'](C1)
# Recover both full member filters. The same relation substitutions reproduce
# the source and parameter App occurrences, without replacing them by atoms.
filter_stats=[]
for f,x,y in [(F0,37,38),(F1,32,33)]:
 dx,z=all_d(f,x);dy,z=all_d(z,y)
 assert dx==domain(x,x+1)and dy==domain(y,y+1)
 forward,reverse=both(z);out,rhs=split(forward);rhs2,out2=split(reverse)
 assert out==out2 and rhs==rhs2
 source,parameter=both(rhs)
 assert sub(out,30,26)==source and sub(sub(out,30,28),y,x)==parameter
 assert ts[out][0]=='I' and ts[source][0]=='I' and ts[parameter][0]=='I'
 filter_stats.append({'member_binders':[x,y],'free_labels':sorted(free(f)),'full_expanded_App_checked':True})
# Reuse only the inspected grammar parser class from an independent source audit.
# No producer setup or proof engine code defines the expected formulas.
SOURCE_GRAMMAR=W/'lanes/integration/q-gamma0-independent-source-review/review_source.py'
assert sha(SOURCE_GRAMMAR)=='8bfb95310148c5bb82571c22681b2fcb1f99619e8bbb79f6ce0263ec5fcd0cf0'
parser_tree=ast.parse(SOURCE_GRAMMAR.read_text())
parser_class=next(n for n in parser_tree.body if isinstance(n,ast.ClassDef)and n.name=='Read')
pair=split
exec(compile(ast.Module(body=[parser_class],type_ignores=[]),str(SOURCE_GRAMMAR),'exec'),globals())
rd=Read()
rd.well(PW0,28,29);rd.well(PW1,28,29);rd.well(W0,30,31);rd.well(W1,30,31)
app_slots=[]
for f,x,y in [(F0,37,38),(F1,32,33)]:
 xx,b=rd.alld(f);yy,b=rd.alld(b);assert(xx,yy)==(x,y)
 out,condition=rd.iff(b);src,param=both(condition)
 rd.app(out,30,x,y);rd.app(src,26,x,y);rd.app(param,28,x,x)
 app_slots.append((out,src,param,x,y))
SEM=W/'lanes/equality-seed/full-q/concrete-interpretation'
for filename,pin in g['data']['canonical']['sources'].items():assert sha(SEM/filename)==pin

DEFS=dict(zip(['G0','G1','ULT','PW0','PW1','C0','C1','C2','C3','W0','W1','F0','F1','wf0','wf1','g28','g29','e28','e29','dr','ds','er','es'],[G0,G1,ULT,PW0,PW1,C0,C1,C2,C3,W0,W1,F0,F1,wf0,wf1,g28,g29,e28,e29,dr,ds,er,es]))
PINS={
 'outer':(D/'native-gamma6-outer-certificate.json','91fcc2afb02e5f12238cb5dbedf1f01e23da9f0931c9c2e926b21e3ad8138df5'),
 'witness':(D/'native-gamma6-witness-certificate.json','9f3b361e92d61619cc09cd8b1f3be42384da1c9016a30b43eb851bfec18858d1'),
 'filter':(D/'native-gamma6-filter-certificate.json','e04717e5e4e47204ca7229e024b2e51f0de1664a660420d738c5326cf630c4b1'),
 'parameter_well':(E/'native-canonical-u-input-p-gamma01-parameter-well-certificate.json','3a4b63abe90d905b1e22065bd956d9ad968142dd45959f5b1f9e178ec386a375'),
 'output_well':(E/'native-canonical-u-input-p-gamma5-well-certificate.json','efc3fc85bab02ec7bebf994323d16122f2e8fc50ac7f418cedf74dff7b7daeca'),
 'domain':(QM/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
 'ops':(K/'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c')}
P={};inputs={}
for name,(path,pin)in PINS.items():
 raw=path.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
 P[name]=json.loads(raw);assert len(P[name]['terms'])<50000
 inputs[name]={'path':str(path.relative_to(W)).replace('\\','/'),'sha256':pin,'bytes':len(raw),'terms':len(P[name]['terms'])}
LITPIN='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
for key,c in P.items():
 assert c['source_pin']==LITPIN
 if key not in ('ops','domain'):
  assert len(c['templates'])==98 and c['templates'][:97]==P['ops']['templates']
  assert c['terms'][:len(P['ops']['terms'])]==P['ops']['terms']
 for field,source in [('canonical_X0_pin','canonical'),('source_U_pin','whole_u'),('field_intake_pin','fields')]:
  if key in ('outer','witness','filter'):assert c[field]==g['PINS'][source][1]
assert len(P['ops']['templates'])==97
CHECKER=g['PINS']['checker'][0];setup=[]
for statement in ast.parse(CHECKER.read_text()).body:
 if isinstance(statement,ast.Assign)and isinstance(statement.targets[0],ast.Tuple):break
 setup.append(statement)
env={'__file__':str(CHECKER)}
exec(compile(ast.Module(body=setup,type_ignores=[]),str(CHECKER),'exec'),env)
replay=env['ns']['replay']
proved={};native_metrics={}
for key,c in P.items():
 tick=time.monotonic();done,sizes,depths,counts=replay(c)
 assert not counts.get('CODE_ALIAS_R00',0)
 proved[key]=done
 native_metrics[key]={'templates':len(done),'seconds':time.monotonic()-tick,'primitive_counts':dict(counts)}
 assert time.monotonic()-START<20
NAMES={k:P[k]['roots'][0]for k in ('outer','witness','filter','parameter_well','output_well')}
ALLOWED={k:{n}for k,n in NAMES.items()}
ALLOWED.update(domain={'domainFreshToProbe2','domainProbe2ToFresh'},ops={'composition','k','nativeS','distribution'})
def instantiate(key,name,actual):
 assert key in proved and name in ALLOWED[key]
 cert=P[key];schema=proved[key][name]
 assert schema['guards']==[] and len(actual)==len(schema['parameters'])
 mapping=dict(zip(schema['parameters'],actual))
 @lru_cache(None)
 def visit(j):
  if j in mapping:return mapping[j]
  t=cert['terms'][j]
  assert t[0]in ('NUM','I','Q','R','E')
  return mk(*t)if t[0]=='NUM'else mk(t[0],visit(t[1]),visit(t[2]))
 for a,b in schema['disequalities']:
  a,b=ts[visit(a)],ts[visit(b)]
  assert a[0]==b[0]=='NUM' and a[1]!=b[1]
 return visit(schema['output'])
for key,expected in {'outer':I(G0,G1),'witness':I(C0,C1),'filter':I(F0,F1),'parameter_well':I(PW1,PW0),'output_well':I(W0,W1)}.items():
 assert instantiate(key,NAMES[key],[])==expected,(key,'wrong exact component')
for key in ['outer','witness','filter']:
 c=P[key];cm=g['load_dag'](c)
 assert {n:cm[v]for n,v in c['definitions'].items()}=={n:DEFS[n]for n in ['G0','G1','ULT','PW0','PW1','C0','C1','C2','C3','W0','W1','F0','F1']}
path=D/'native-gamma6-complete-linked-certificate.json'
raw=path.read_bytes()
assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()=='ab640032134df4fab1459e17701fa1451a20075e40ebd2600da3b1e0f59a41a0'
cert=json.loads(raw);assert len(cert['terms'])<50000
positions={'clause_index':6,'original_gamma6':7603,'target_gamma6':1361,'original_p0':8078,'target_p0':1836,'whole_p0_substitution':[31,26]}
sourcepins=dict(zip(['canonical_X0','intermediate_U','field_intake'],[g['PINS'][k][1]for k in ['canonical','whole_u','fields']]))
def verify(c):
 assert c['format']=='complete-canonical-input-p-gamma6-linked-v1'
 assert c['export']=='canonicalInputPGamma6ToIntermediate'
 assert c['parent_pins']=={k:v[1]for k,v in PINS.items()}
 assert c['parent_files']=={k:v['path']for k,v in inputs.items()}
 assert c['source_pins']==sourcepins and c['source_positions']==positions
 assert len(c['terms'])<50000 and all(t[0]!='VAR'for t in c['terms'])
 cm=g['load_dag'](c)
 assert {k:cm[v]for k,v in c['definitions'].items()}==DEFS
 rows=[];dependencies=[];calls={}
 for index,row in enumerate(c['proof']):
  rule,args=row['rule'],row['args']
  if rule=='CALL':
   result=instantiate(row['parent'],row['export'],[cm[a]for a in args])
   dependencies.append([]);calls[index]=(row['parent'],row['export'])
  elif rule=='MP':
   assert len(args)==2 and all(type(a)is int and 0<=a<index for a in args)
   a,b=split(rows[args[0]]);assert a==rows[args[1]]
   result=b;dependencies.append(args)
  else:
   assert rule=='GEN'and len(args)==2
   label,prior=args;assert type(prior)is int and 0<=prior<index
   assert ts[cm[label]][0]=='NUM'
   result=mk('Q',cm[label],rows[prior]);dependencies.append([prior])
  assert result==cm[row['formula']],(index,rule)
  rows.append(result)
 assert c['endpoint']==len(rows)-1 and rows[-1]==cm[c['output']]==I(G0,ULT)
 reached=set()
 def visit(i):
  if i in reached:return
  reached.add(i)
  for parent in dependencies[i]:visit(parent)
 visit(c['endpoint'])
 used={calls[i]for i in reached if i in calls}
 assert {key for key,name in used}==set(PINS)
 return reached,used
reached,used=verify(cert)
# Check reachable native proof closure, not just dead entries in a parent list.
native_reached=set();primitives=Counter()
def visit_native(key,name,index):
 triple=(key,name,index)
 if triple in native_reached:return
 native_reached.add(triple)
 row=proved[key][name]['proof'][index];rule,args=row['rule'],row['args']
 if rule=='CALL':
  target=args[0];visit_native(key,target,proved[key][target]['endpoint'])
 elif rule=='MP':
  for prior in args:visit_native(key,name,prior)
 elif rule=='GEN':visit_native(key,name,args[1])
 else:primitives[rule]+=1
for key,name in used:visit_native(key,name,proved[key][name]['endpoint'])
assert not(set(primitives)-{'R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218'})
negative=[]
def reject(label,edit):
 bad=copy.deepcopy(cert);edit(bad)
 try:verify(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('mutation accepted',label))
reject('wrong canonical source pin',lambda c:c['source_pins'].__setitem__('canonical_X0','0'*64))
reject('wrong literal clause selection',lambda c:c['source_positions'].__setitem__('target_gamma6',825))
reject('dropped input Well definition',lambda c:c['definitions'].__setitem__('PW1',c['definitions']['W1']))
reject('unconditional target conclusion',lambda c:c.__setitem__('output',c['definitions']['ULT']))
reject('forged parent pin',lambda c:c['parent_pins'].__setitem__('witness','0'*64))
reject('unproved substitution inference',lambda c:c['proof'][0].__setitem__('rule','SUBST'))
mi=next(i for i,r in enumerate(cert['proof'])if r['rule']=='MP')
gi=next(i for i,r in enumerate(cert['proof'])if r['rule']=='GEN')
reject('reversed modus ponens',lambda c:c['proof'][mi]['args'].reverse())
reject('future modus ponens premise',lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
reject('future generalization premise',lambda c:c['proof'][gi]['args'].__setitem__(1,gi))
wi=next(i for i,r in enumerate(cert['proof'])if r.get('parent')=='output_well')
reject('substituted unrelated proved component',lambda c:c['proof'][wi].update(parent='filter',export=NAMES['filter']))
for key in ('witness','filter'):
 bad=copy.deepcopy(P[key]);bad['templates'][-1]['disequalities'].pop(0)
 try:replay(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(key+' actual required native guard removed')
 else:raise AssertionError(('native mutation accepted',key))
# The diagonal must not silently become the ordinary edge or reverse diagonal.
for (out,src,param,x,y) in app_slots:
 for label,args in [('parameter ordinary edge',(28,x,y)),('parameter y diagonal',(28,y,y)),('source row in parameter',(26,x,x))]:
  try:rd.app(param,*args)
  except AssertionError:negative.append(label+' rejected at members '+str((x,y)))
  else:raise AssertionError(('wrong App arguments accepted',label))
assert time.monotonic()-START<25 and all(len(c['terms'])<50000 for c in [cert]+list(P.values()))
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_COMPLETE_GAMMA6_SOURCE_NATIVE_CONSUMPTION_PASS','reviewer_sha256':sha(SELF),'independent_source_grammar_sha256':sha(SOURCE_GRAMMAR),'root_checker_source_sha256':sha(W/'review/q-gamma0-complete-review-20261119.py'),'prior_independent_source_reader_sha256':sha(BASE),'native_checker_sha256':sha(CHECKER),'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_path':str(path.relative_to(W)).replace('\\','/'),'export':cert['export'],'source_pins':sourcepins,'source_positions':positions,'source_chain':'canonical9457 -> U9325 -> inputP8084 -> P0_8078 -> whole31-to26 substitution -> seventh conjunct; target whole-U inputP -> P0_1836 -> literal1361','full_definitions_checked':list(DEFS),'free_endpoint_labels':sorted(free(G0)),'same_output_witnesses':[30,31],'full_filter_checks':filter_stats,'expanded_App_grammar_checks':6,'full_Well_grammar_checks':4,'filter':'App(output30,x,y) iff App(source26,x,y) AND App(parameter28,x,x)','parent_inputs':inputs,'native_replays':native_metrics,'linked_rows':len(cert['proof']),'reachable_linked_rows':len(reached),'consumed_exports':sorted([list(t)for t in used]),'reachable_native_rows':len(native_reached),'reachable_native_primitives':dict(primitives),'negative_controls':negative,'bytes':len(raw),'serialized_terms':len(cert['terms']),'independent_working_terms':len(ts),'seconds':time.monotonic()-START,'scope':'One exact complete canonical input-P Gamma6 implication under the pinned native Q218 rules. No full P0/P/U/X0 equivalence, no new literal machine bound, no Lean/Rocq kernel theorem.'}
OUT.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:report[k]for k in ['status','export','certificate_sha256','linked_rows','reachable_linked_rows','reachable_native_rows','negative_controls','seconds','scope']},indent=2))
