"""Standalone output-P guard source/native audit. No producer/helper imports."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory'
OUT=HERE/'independent-review.json';assert not OUT.exists()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
SOURCE={
'canonical':(K/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'),
'whole_u':(E/'native-canonical-u-existsupport4097-to32-linked-certificate.json','ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7'),
'fields':(E/'native-canonical-u-four-domain-arrows-certificate.json','d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148'),
'intake':(E/'canonical-input-p-p0-source-intake.json','a0e3fad7dd2ec7f5bff5d6b370597bc290d7f5eb5609fcbf691d147ebe01107d'),
'checker':(M/'check-native-library-q218.py','b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'),
'native_reader':(E/'review_native_implication_transport.py','e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'),
'native_base':(M/'native-r-only-library-q218.json','3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'),
'source_audit':(K/'q218-logical-delta-audit.json','a2583eccf6b374f3a90bdde22216e2d537fa88e3efe3bd3b72fb30829b8fcc29'),
'grammar':(K/'expand_supported_definition_block_v1.py','f89cc489e62d94443b1608da5dcb26dc5917a6b9ac008a9cfa018da2434ed51b'),
'comprehension':(W/'lanes/equality-seed/full-q/concrete-interpretation/finite-comprehension-list.txt','3782eb6fa0d7e0ec0e5dd0228e0bba1a9cb1cc980dd52c7c78ba743f4161f528')}
def load(path,pin):
 raw=path.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
 c=json.loads(raw);assert len(c.get('terms',[]))<50000;return c
for path,pin in SOURCE.values():assert path.stat().st_size<3*1048576 and sha(path)==pin
src={k:load(*SOURCE[k])for k in ['canonical','whole_u','fields','intake']}
ts=[];pool={}
def mk(*t):
 if t not in pool:
  assert len(ts)<50000;pool[t]=len(ts);ts.append(t)
 return pool[t]
def N(n):return mk('NUM',n)
F=N(1)
def I(a,b):return mk('I',a,b)
def Q(v,a):return mk('Q',N(v),a)
def R(a,b):return mk('R',N(a),N(b))
def neg(a):return I(a,F)
def AND(a,b):return neg(I(a,neg(b)))
def OR(a,b):return I(neg(a),b)
def IFF(a,b):return AND(I(a,b),I(b,a))
def EX(v,b):return neg(Q(v,neg(b)))
def unpack(j,tag='I'):
 t=ts[j];assert t[0]==tag;return t[1:]
def both(j):
 a,f=unpack(j);assert f==F;a,b=unpack(a);b,f=unpack(b);assert f==F;return a,b
def qbody(j):
 v,b=unpack(j,'Q');assert ts[v][0]=='NUM';return ts[v][1],b
def all_d(j,v):
 z,b=qbody(j);assert z==v;return unpack(b)
def exbody(j,v):
 q,f=unpack(j);assert f==F;z,b=qbody(q);assert z==v;b,f=unpack(b);assert f==F;return b
def load_dag(c):
 out=[]
 for j,t in enumerate(c['terms']):
  assert t[0]in('NUM','VAR','I','Q','R','E')
  if t[0]in('NUM','VAR'):out.append(mk(*t))
  else:
   assert len(t)==3 and all(type(x)is int and 0<=x<j for x in t[1:]);out.append(mk(t[0],out[t[1]],out[t[2]]))
 return out
maps={k:load_dag(c)for k,c in src.items()}
def at(k,j):return maps[k][j]
@lru_cache(None)
def free(j):
 t=ts[j]
 if t[0]=='NUM':assert j==F;return frozenset()
 if t[0]in('R','E'):return frozenset(ts[v][1]for v in t[1:])
 if t[0]=='I':return free(t[1])|free(t[2])
 assert t[0]=='Q';return free(t[2])-{ts[t[1]][1]}
@lru_cache(None)
def labels(j):
 t=ts[j]
 if t[0]=='NUM':return frozenset()
 if t[0]in('R','E'):return frozenset(ts[v][1]for v in t[1:])
 if t[0]=='I':return labels(t[1])|labels(t[2])
 return labels(t[2])|{ts[t[1]][1]}
captures=[]
@lru_cache(None)
def sub(j,a,b):
 if a==b or a not in free(j):return j
 t=ts[j]
 if t[0]in('R','E'):return mk(t[0],*[N(b if ts[v][1]==a else ts[v][1])for v in t[1:]])
 if t[0]=='I':return I(sub(t[1],a,b),sub(t[2],a,b))
 assert t[0]=='Q';v=ts[t[1]][1];body=t[2];assert v!=a
 if v==b:
  z=max(labels(body)|{a,b})+1;captures.append([a,b,v,z]);body=sub(body,v,z);v=z
 return Q(v,sub(body,a,b))
def clauses(j):
 out=[]
 for _ in range(10):a,j=both(j);out.append(a)
 return out+[j]
def fields(j):
 dr,j=all_d(j,29);ds,j=all_d(j,30);ws,j=unpack(j);ps,j=unpack(j)
 dt,j=both(exbody(j,31));du,j=both(exbody(j,32));wt,j=both(j);pt,union=both(j)
 return[dr,ds,ws,ps,dt,du,wt,pt,union]
def pparts(j):
 a,_=qbody(j);da,j=all_d(j,a);b,_=qbody(j);db,j=all_d(j,b);well,j=unpack(j);ss,p0=unpack(j);return(a,b,da,db,well,ss,p0)
old=at('whole_u',src['whole_u']['definitions']['OutputWholeU']);new=at('canonical',9325)
j=at('canonical',9457)
for side in src['intake']['source_path']['to_literal_U9325_ast_child_path']:
 assert side in(1,2)and ts[j][0]in('I','Q');j=ts[j][side]
assert j==new
of,nf=fields(old),fields(new)
assert of==[at('fields',x)for x in src['fields']['definitions']['old_fields']]
assert nf==[at('canonical',x)for x in[723,728,3209,8084,1006,1011,4246,9292,9301]]
cp,tp=pparts(nf[3]),pparts(of[3]);assert cp[:2]==(31,32)and tp[:2]==(26,27)
assert cp[-1]==at('canonical',8078)and tp[-1]==at('fields',1836)
common=sub(cp[-1],31,26);assert sub(common,32,27)==common

OUTPUT_INTAKE=W/'lanes/integration/q-canonical-output-p-intake/output-p-intake.json'
OUTPUT_PIN='2be21faced617af54569fff9584de5d31241d98400f58a3d39c558d334b7f2aa'
intake=load(OUTPUT_INTAKE,OUTPUT_PIN)
# Source roles come from the actual positive output-P position inside each U.
canonical_output=nf[7];intermediate_output=of[7]
assert canonical_output==at('canonical',9292)and intermediate_output==at('fields',2923)
cc,ii=pparts(canonical_output),pparts(intermediate_output)
assert cc[:2]==(33,34)and ii[:2]==(28,29)
assert list(cc[2:])==[at('canonical',j)for j in[1619,2089,5288,8325,9286]]
assert list(ii[2:])==[at('fields',j)for j in[26,31,542,1928,2917]]
canonical_well,canonical_subset=cc[4],cc[5]
CW=sub(sub(canonical_well,33,28),34,29)
CS=sub(sub(canonical_subset,33,28),34,29)
IW,IS=ii[4],ii[5]
assert free(CW)==free(IW)=={1,28,29}
assert free(CS)==free(IS)=={1,28,31}
assert free(canonical_output)==free(intermediate_output)=={1,31}
assert intake['source_positions']=={'canonical_C1':9457,'canonical_U':9325,'canonical_output_P':9292,'intermediate_output_P':2923,'canonical_fields':[1619,2089,5288,8325,9286],'intermediate_fields':[26,31,542,1928,2917]}
assert intake['target_outer_formula_alignment']==[[33,28],[34,29]]
# Polarity is computed along the actual supplied path after recovering the field.
def descend_polarity(root,path):
 sign=1
 for side in path:
  assert side in(1,2)and ts[root][0]in('I','Q')
  if ts[root][0]=='I'and side==1:sign=-sign
  root=ts[root][side]
 return root,sign
for key,u,p in[('canonical',new,canonical_output),('intermediate',old,intermediate_output)]:
 assert descend_polarity(u,intake['U_polarity_paths'][key]['output_P'])==(p,1)
# Full grammar parser permits each actual local domain probe, including target
# member4097 with probe32. It does not assume the probes changed uniformly.
grammar_stats={'domains':[],'apps':[],'wells':[],'neighborhoods':0}
def domain_check(j,v):
 k,b=qbody(j);assert k not in(1,v)and b==I(R(1,k),R(v,k));grammar_stats['domains'].append([v,k])
def ad(j,blocked):
 v,b=qbody(j);assert v not in blocked
 d,b=unpack(b);domain_check(d,v);return v,b
def ed(j,blocked):
 q,f=unpack(j);assert f==F;v,_=qbody(q);assert v not in blocked
 d,b=both(exbody(j,v));domain_check(d,v);return v,b
def iff_check(j,a,b):assert both(j)==(I(a,b),I(b,a))
def nb_check(j,x,y):
 a,b=both(j);q,aa=qbody(a);r,bb=qbody(b)
 assert q==r==4096 and q not in(1,x,y)
 iff_check(aa,R(x,q),R(y,q));iff_check(bb,R(q,x),R(q,y));grammar_stats['neighborhoods']+=1
def sing_check(j,x,s,blocked):
 k,b=ad(j,blocked|{1,x,s});a,rev=both(b);mem,n=unpack(a);assert mem==R(s,k)and rev==I(n,mem);nb_check(n,k,x)
def dbl_check(j,x,y,t,blocked):
 k,b=ad(j,blocked|{1,x,y,t});a,rev=both(b);mem,n=unpack(a);assert mem==R(t,k)and rev==I(n,mem)
 na,nb=unpack(n);a,f=unpack(na);assert f==F;nb_check(a,k,x);nb_check(nb,k,y)
def pair_check(j,x,y,p,blocked):
 s,b=ed(j,blocked|{1,x,y,p});t,b=ed(b,blocked|{1,x,y,p,s})
 a,b=both(b);c,d=both(b);bound=blocked|{p,s,t}
 sing_check(a,x,s,bound);dbl_check(c,x,y,t,bound);dbl_check(d,s,t,p,bound)
def app_check(j,row,x,y,blocked):
 p,b=ed(j,blocked|{1,row,x,y});a,b=both(b);assert a==R(row,p);pair_check(b,x,y,p,blocked|{row,p})
 grammar_stats['apps'].append([row,x,y])
def well_check(j,row,supp):
 p,b=ad(j,{1,row,supp});x,b=ad(b,{1,row,supp,p});y,b=ad(b,{1,row,supp,p,x})
 premise,conclusion=unpack(b);mem,pr=both(premise)
 assert mem==R(row,p)and both(conclusion)==(R(supp,x),R(supp,y))
 pair_check(pr,x,y,p,{row,supp,p,x,y});grammar_stats['wells'].append([row,supp])
def subset_check(j,row,ambient):
 x,b=ad(j,{1,row,ambient});y,b=ad(b,{1,row,ambient,x});a,b=unpack(b)
 app_check(a,row,x,y,{row,ambient,x,y});app_check(b,ambient,x,y,{row,ambient,x,y});return[x,y]
well_check(CW,28,29);well_check(IW,28,29)
assert subset_check(CS,28,31)==[35,36]
assert subset_check(IS,28,31)==[30,4097]
parent_path=K/'native-neighborhood-probe-change-certificate.json'
PARENT_PIN='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
parent=load(parent_path,PARENT_PIN)
TASKS={
'well':{'file':'native-output-p-well-certificate.json','pin':'ba7edf00b2e2376083f687d91f64b5340bb1daaa3978cfec3b6d5e72cd0f27c6','name':'canonicalOutputPRetainedCanonicalWellToIntermediateWell542','A':CW,'B':IW,'raw':canonical_well,'positions':(5288,542),'free':[1,28,29]},
'subset':{'file':'native-output-p-subset-certificate.json','pin':'463b9d5704695795655e5b6c81d9b9720a1292a9e40b884592d57eff622e85fc','name':'canonicalOutputPRetainedCanonicalSubsetToIntermediateSubset1928','A':CS,'B':IS,'raw':canonical_subset,'positions':(8325,1928),'free':[1,28,31]}}
def select(c,j):
 @lru_cache(None)
 def visit(k):
  t=c['terms'][k];assert t[0]in('NUM','I','Q','R','E')
  return mk(*t)if t[0]=='NUM'else mk(t[0],visit(t[1]),visit(t[2]))
 return visit(j)
def source_check(c,key):
 t=TASKS[key];word='Well'if key=='well'else'Subset';a,b=t['positions']
 assert c['format']=='native-canonical-output-p-'+key+'-v1'
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 assert c['parent_certificate_sha256']==PARENT_PIN
 assert c['canonical_X0_pin']==SOURCE['canonical'][1]and c['source_U_pin']==SOURCE['whole_u'][1]and c['field_intake_pin']==SOURCE['fields'][1]
 assert c['output_p_intake_sha256']==OUTPUT_PIN
 assert c['source_positions']=={'canonical_output_p':9292,'intermediate_output_p':2923,'canonical_guard':a,'intermediate_guard':b,'selected_substitutions':[[33,28],[34,29]],'free_labels':t['free']}
 assert c['terms'][:len(parent['terms'])]==parent['terms']and c['templates'][:97]==parent['templates']and len(c['templates'])==98
 expected={'RetainedCanonical'+word:t['A'],'Intermediate'+word+str(b):t['B'],'OriginalCanonical'+word+str(a):t['raw'],'CanonicalOutputP9292':canonical_output,'IntermediateOutputP2923':intermediate_output}
 assert{k:select(c,j)for k,j in c['definitions'].items()}==expected
 root=c['templates'][-1];assert c['roots']==[t['name']]==[root['name']]
 assert not root['parameters']and not root['guards']and select(c,root['output'])==I(t['A'],t['B'])
 assert all(c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]for a,b in root['disequalities'])
 return root
checker=SOURCE['checker'][0];body=[]
for st in ast.parse(checker.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(checker)};exec(compile(ast.Module(body=body,type_ignores=[]),str(checker),'exec'),env);replay=env['ns']['replay']
start=time.monotonic();done,_,_,_=replay(parent);assert len(done)==97
parent_seconds=time.monotonic()-start
results={};negatives=[]
def inject(c,j):
 ix={tuple(t):k for k,t in enumerate(c['terms'])}
 @lru_cache(None)
 def go(k):
  t=ts[k];z=t if t[0]=='NUM'else(t[0],go(t[1]),go(t[2]))
  if z not in ix:ix[z]=len(c['terms']);c['terms'].append(list(z))
  return ix[z]
 return go(j)
for key,t in TASKS.items():
 path=W/'lanes/integration/q-output-p-guards'/t['file'];c=load(path,t['pin']);root=source_check(c,key)
 tick=time.monotonic();proved,sz,depth,counts=replay(c);elapsed=time.monotonic()-tick
 assert len(proved)==98 and not counts.get('CODE_ALIAS_R00',0)
 reached=set();root_rows=set();primitives=Counter();todo=[(t['name'],root['endpoint'])]
 while todo:
  name,j=todo.pop()
  if(name,j)in reached:continue
  reached.add((name,j))
  if name==t['name']:root_rows.add(j)
  r=proved[name]['proof'][j];rule,args=r['rule'],r['args']
  if rule=='CALL':todo.append((args[0],proved[args[0]]['endpoint']))
  elif rule=='MP':todo.extend((name,a)for a in args)
  elif rule=='GEN':todo.append((name,args[1]))
  else:primitives[rule]+=1
 assert root_rows==set(range(len(root['proof'])))
 assert set(primitives)<={'R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218'}
 def reject(label,edit,native=False):
  bad=copy.deepcopy(c);edit(bad)
  try:
   if native:replay(bad)
   else:source_check(bad,key)
  except(AssertionError,KeyError,ValueError,TypeError,IndexError):negatives.append(key+': '+label)
  else:raise AssertionError(('bad guard accepted',key,label))
 reject('reversed guard implication',lambda q:q['templates'][-1].__setitem__('output',inject(q,I(t['B'],t['A']))))
 reject('unconditional intermediate guard',lambda q:q['templates'][-1].__setitem__('output',inject(q,t['B'])))
 reject('wrong ambient row or support',lambda q:q['templates'][-1].__setitem__('output',inject(q,I(sub(t['A'],31 if key=='subset' else 29,26),t['B']))))
 reject('wrong source field',lambda q:q['source_positions'].__setitem__('canonical_guard',8325 if key=='well' else 5288))
 reject('required native disequality removed',lambda q:q['templates'][-1]['disequalities'].pop(0),True)
 reject('wrong native endpoint',lambda q:q['templates'][-1].__setitem__('endpoint',0),True)
 reject('unpaid native inference',lambda q:q['templates'][-1]['proof'][0].__setitem__('rule','SUBST'),True)
 if key=='subset':
  x,bb=qbody(t['A']);_,inner=unpack(bb);y,body2=qbody(inner)
  captured=Q(x,I(unpack(bb)[0],Q(31,sub(body2,y,31))))
  assert free(captured)!=free(t['A'])
  reject('member binder captures ambient output row31',lambda q:q['templates'][-1].__setitem__('output',inject(q,I(captured,t['B']))))
 results[key]={'certificate':str(path.relative_to(W)),'sha256':t['pin'],'export':t['name'],'root_rows':len(root['proof']),'root_rows_reached':len(root_rows),'all_native_rows_reached':len(reached),'native_primitives_reached':dict(primitives),'native_guard_count':len(root['disequalities']),'bytes':path.stat().st_size,'terms':len(c['terms']),'replay_seconds':elapsed,'endpoint_free_labels':sorted(free(t['A'])|free(t['B']))}
 assert time.monotonic()-START<20
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_OUTPUT_P_WELL_SUBSET_SOURCE_NATIVE_PASS','reviewer_sha256':sha(Path(__file__)),'source_inputs':{k:{'path':str(p.relative_to(W)),'sha256':h}for k,(p,h)in SOURCE.items()},'output_intake_sha256':OUTPUT_PIN,'parent97_sha256':PARENT_PIN,'parent97_replay_seconds':parent_seconds,'source_ancestry':'C1_9457 -> U9325 and pinned intermediate whole U; positive output-P fields9292/2923; canonical binders33/34 aligned to28/29','direction':'retained canonical aligned guards imply intermediate guards','shared_U_output_witnesses':[31,32],'grammar_checks':grammar_stats,'results':results,'negative_controls':negatives,'source_capture_events':captures,'working_terms':len(ts),'seconds':time.monotonic()-START,'authorship':{'candidate_producer':'q_gamma0 producer, separate from this auditor','reviewer':'q_parameter_well_audit','executed_dependencies':'only the pinned prior independent native checker and its pinned native-rule reader; no producer helpers imported','source_intake':'cross-checked as source metadata, never a logical premise'},'scope':'Exactly two native output-P guard implications. No output-P0/P/U/X0, intended-theory calibration, kernel or machine theorem.'}
with OUT.open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({k:report[k]for k in ['status','reviewer_sha256','results','negative_controls','working_terms','seconds']},indent=2))
