"""Independent whole-U field source and native supplier audit. No P replay."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
START=time.monotonic();W=Path(__file__).resolve().parents[3];HERE=Path(__file__).resolve().parent
E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
PINS={
 'canonical':(K/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'),
 'whole_u':(E/'native-canonical-u-existsupport4097-to32-linked-certificate.json','ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7'),
 'fields':(E/'native-canonical-u-four-domain-arrows-certificate.json','d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148'),
 'input_well':(E/'native-canonical-u-input-well-certificate.json','1c9861026fb101409b8c9e9c2e54283ffed4b1f58f870a4d0eb561307d0ae067'),
 'output_well':(E/'native-canonical-u-output-well-certificate.json','eb2603618c3806800f14441f0e35c79081c39ae4d1be3daec0e8409704bc29cb'),
 'union':(E/'native-canonical-u-union-certificate.json','4f2242beb17eeee313600b7d87a9b8e4ea057bad766a9efe2db96d7ba418c1d7'),
 'intake':(E/'canonical-input-p-p0-source-intake.json','a0e3fad7dd2ec7f5bff5d6b370597bc290d7f5eb5609fcbf691d147ebe01107d'),
 'ops':(K/'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'),
 'domain':(W/'lanes/q-machine/viable-alternative/native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
 'base':(M/'native-r-only-library-q218.json','3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'),
 'checker':(M/'check-native-library-q218.py','b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'),
 'native_reader':(E/'review_native_implication_transport.py','e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'),
 'audit':(K/'q218-logical-delta-audit.json','a2583eccf6b374f3a90bdde22216e2d537fa88e3efe3bd3b72fb30829b8fcc29'),
 'grammar_reader':(W/'lanes/integration/q-gamma0-independent-source-review/review_source.py','8bfb95310148c5bb82571c22681b2fcb1f99619e8bbb79f6ce0263ec5fcd0cf0'),
 'supported_grammar':(K/'expand_supported_definition_block_v1.py','f89cc489e62d94443b1608da5dcb26dc5917a6b9ac008a9cfa018da2434ed51b'),
 'pu_grammar':(K/'expand_pu_definition_block_v1.py','e2babb3a6b82bc3d8a9a4b6d9d161d302fa3bf5e83ecf64cff26c36fee9a93d8')}
inputs={};data={};report={'utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(Path(__file__))}
def cap():assert time.monotonic()-START<24,'bounded audit time cap'
for key,(path,pin)in PINS.items():
 b=path.read_bytes();assert hashlib.sha256(b).hexdigest()==pin and len(b)<3*1048576
 inputs[key]={'path':str(path.relative_to(W)).replace('\\','/'),'sha256':pin,'bytes':len(b)}
 if path.suffix=='.json':
  data[key]=json.loads(b);assert len(data[key].get('terms',[]))<50000
  inputs[key]['terms']=len(data[key].get('terms',[]))
ts=[];pool={}
def mk(*t):
 if t not in pool:pool[t]=len(ts);ts.append(t)
 return pool[t]
def num(x):return mk('NUM',x)
F=num(1)
def I(a,b):return mk('I',a,b)
def Q(v,a):return mk('Q',num(v),a)
def N(a):return I(a,F)
def AND(a,b):return N(I(a,N(b)))
def OR(a,b):return I(N(a),b)
def ED(v,d,b):return N(Q(v,N(AND(d,b))))
def AD(v,d,b):return Q(v,I(d,b))
def R(a,b):return mk('R',num(a),num(b))
def DOM(r,p):return Q(p,I(R(1,p),R(r,p)))
def reader(c):
 @lru_cache(None)
 def at(j):
  assert type(j)is int and 0<=j<len(c['terms']);t=c['terms'][j]
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0;return num(t[1])
  assert t[0]in('I','Q','R','E')and len(t)==3 and all(type(k)is int and 0<=k<j for k in t[1:])
  return mk(t[0],at(t[1]),at(t[2]))
 return at
reads={key:reader(c)for key,c in data.items()if 'terms'in c}
def pair(j,tag='I'):t=ts[j];assert t[0]==tag;return t[1:]
def both(j):a,f=pair(j);assert f==F;a,b=pair(a);b,f=pair(b);assert f==F;return a,b
@lru_cache(None)
def free(j):
 t=ts[j]
 if t[0]=='NUM':assert j==F;return frozenset()
 if t[0]in('R','E'):return frozenset(ts[x][1]for x in t[1:])
 if t[0]=='I':return free(t[1])|free(t[2])
 assert t[0]=='Q';return free(t[2])-{ts[t[1]][1]}
grammar=ast.parse(PINS['grammar_reader'][0].read_text());cl=next(z for z in grammar.body if isinstance(z,ast.ClassDef)and z.name=='Read')
exec(compile(ast.Module(body=[cl],type_ignores=[]),str(PINS['grammar_reader'][0]),'exec'),globals())
class AuditRead(Read):
 def __init__(self):self.domains=[];self.wells=[];self.apps=[];self.nb_count=0
 def dom(self,j,r):super().dom(j,r);self.domains.append([r,self.q(j)[0]])
 def well(self,j,r,s):super().well(j,r,s);self.wells.append([r,s])
 def app(self,j,r,x,y):super().app(j,r,x,y);self.apps.append([r,x,y])
 def nb(self,j,x,y):super().nb(j,x,y);self.nb_count+=1
rd=AuditRead()
def all_d(j,v):z,b=rd.q(j);assert z==v;d,b=pair(b);rd.dom(d,v);return d,b
def ex_d(j,v):z,b=rd.q(rd.neg(j));assert z==v;d,b=both(rd.neg(b));rd.dom(d,v);return d,b
def fields(j):
 dr,j=all_d(j,29);ds,j=all_d(j,30);ws,j=pair(j);ps,j=pair(j)
 dt,j=ex_d(j,31);du,j=ex_d(j,32);wt,j=both(j);pt,un=both(j)
 return[dr,ds,ws,ps,dt,du,wt,pt,un]
def rebuild(fs):
 dr,ds,ws,ps,dt,du,wt,pt,un=fs
 return AD(29,dr,AD(30,ds,I(ws,I(ps,ED(31,dt,ED(32,du,AND(wt,AND(pt,un))))))))
C=reads['canonical'];U=reads['whole_u'];D=reads['fields'];canu=C(9325);oldu=U(data['whole_u']['definitions']['OutputWholeU'])
assert data['canonical']['roots']['X0Composition_X17']==9457
j=C(9457);path=data['intake']['source_path']['to_literal_U9325_ast_child_path']
for side in path:assert side in(1,2)and ts[j][0]in('I','Q');j=ts[j][side]
assert j==canu
old,new=fields(oldu),fields(canu)
canonical_ids=[723,728,3209,8084,1006,1011,4246,9292,9301]
assert new==[C(i)for i in canonical_ids]
assert free(oldu)==free(canu)=={1,27}
assert rebuild(old)==oldu and rebuild(new)==canu
for file,pin in data['canonical']['sources'].items():assert sha(W/'lanes/equality-seed/full-q/concrete-interpretation'/file)==pin
# Full raw Well and Union formulas, not uninterpreted labels.
for fs in[old,new]:
 rd.well(fs[2],29,30);rd.well(fs[6],31,32)
 x,b=rd.alld(fs[8]);y,b=rd.alld(b);out,cond=rd.iff(b);left,right=pair(cond)
 rd.app(out,31,x,y);rd.app(rd.neg(left),27,x,y);rd.app(right,29,x,y)
 assert len({1,27,29,31,x,y})==6
# Preserve each complete P subformula and verify its initial domain/Subset/P0 skeleton.
p_shapes=[]
for side,fs in [('intermediate',old),('canonical',new)]:
 for index,ambient in [(3,29),(7,31)]:
  a,b=rd.alld(fs[index]);s,b=rd.alld(b);well,b=pair(b);subset,p0=pair(b);rd.well(well,a,s)
  x,b=rd.alld(subset);y,b=rd.alld(b);app1,app2=pair(b);rd.app(app1,a,x,y);rd.app(app2,ambient,x,y)
  clauses=[];b=p0
  for _ in range(10):u,b=both(b);clauses.append(u)
  clauses.append(b);assert all(free(u)=={1,a}for u in clauses)
  assert free(fs[index])=={1,ambient}
  p_shapes.append({'side':side,'field':index,'row':a,'support':s,'ambient':ambient,'subset_members':[x,y],'clauses':len(clauses)})
assert old[0]==DOM(29,25)and old[1]==DOM(30,26)and old[4]==DOM(31,27)and old[5]==DOM(32,28)
assert new[0]==DOM(29,30)and new[1]==DOM(30,31)and new[4]==DOM(31,32)and new[5]==DOM(32,33)
expected_domains=[I(new[0],old[0]),I(new[1],old[1]),I(old[4],new[4]),I(old[5],new[5])]
names=['input_row29','input_support30','output_row31','output_support32'];positions=[0,1,4,5]
def check_domain_source(c):
 at=reader(c);assert c['format']=='exact-canonical-u-four-domain-arrows-v1'
 assert c['source_U_pin']==PINS['whole_u'][1]and c['canonical_X0_pin']==PINS['canonical'][1]
 assert c['parent_pins']=={k:PINS[k][1]for k in['domain','ops']}
 assert {k:[at(i)for i in v]if isinstance(v,list)else at(v)for k,v in c['definitions'].items()}=={'AlignedIntermediateU':oldu,'CanonicalC1U9325':canu,'old_fields':old,'canonical_fields':new}
 assert len(c['proofs'])==4
 for i,p in enumerate(c['proofs']):
  assert p['name']==names[i]and p['row']==29+i and p['probe_from']==[30,31,27,28][i]and p['probe_to']==[25,26,32,33][i]
  assert at(p['output'])==expected_domains[i]and p['endpoint']==4 and len(p['proof'])==5
check_domain_source(data['fields'])
ROOTS={'input_well':'canonicalC1InputWellToIntermediateUInputWell','output_well':'intermediateUOutputWellToCanonicalC1OutputWell','union':'intermediateUUnionToCanonicalC1Union'}
EXPECTED={'input_well':I(new[2],old[2]),'output_well':I(old[6],new[6]),'union':I(old[8],new[8])}
DEFS={'input_well':{'CanonicalInputWell3209':new[2],'IntermediateInputWell':old[2]},'output_well':{'IntermediateOutputWell':old[6],'CanonicalOutputWell4246':new[6]},'union':{'IntermediateUnion':old[8],'CanonicalUnion9301':new[8]}}
def native_source(key,c):
 at=reader(c);root=c['templates'][-1];assert c['roots']==[ROOTS[key]]==[root['name']]
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 for name,skey in [('source_U_pin','whole_u'),('field_intake_pin','fields'),('canonical_X0_pin','canonical'),('parent_certificate_sha256','ops')]:assert c[name]==PINS[skey][1]
 assert len(c['templates'])==98 and c['templates'][:97]==data['ops']['templates']and c['terms'][:len(data['ops']['terms'])]==data['ops']['terms']
 assert {k:at(v)for k,v in c['definitions'].items()}==dict(DEFS[key],IntermediateWholeU=oldu,CanonicalC1U9325=canu)
 assert at(root['output'])==EXPECTED[key]and root['parameters']==root['guards']==[]
 assert all(c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]for a,b in root['disequalities'])
 return root
for key in ROOTS:native_source(key,data[key])
source_neg=[]
def reject(label,fn,dest):
 try:fn()
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):dest.append(label)
 else:raise AssertionError('invalid input accepted: '+label)
for key in ROOTS:
 bad=copy.deepcopy(data[key]);bad['templates'][-1]['output']=bad['definitions'][next(iter(DEFS[key]))];reject(key+' unconditional endpoint',lambda:native_source(key,bad),source_neg)
 bad=copy.deepcopy(data[key]);bad['templates'][-1]['guards']=[[0,1]];reject(key+' open order guard',lambda:native_source(key,bad),source_neg)
bad=copy.deepcopy(data['fields']);bad['definitions']['old_fields'][3]=bad['definitions']['old_fields'][7];reject('swapped input/output P',lambda:check_domain_source(bad),source_neg)
bad=copy.deepcopy(data['fields']);bad['proofs'][2]['probe_to']=33;reject('wrong output domain probe',lambda:check_domain_source(bad),source_neg)
wrong=list(new);wrong[2]=new[3];reject('missing input Well in whole U',lambda:(_ for _ in ()).throw(AssertionError())if rebuild(wrong)!=canu else None,source_neg)
x,b=rd.alld(new[8]);y,b=rd.alld(b);out,cond=rd.iff(b);a,b=pair(cond)
reject('union input row mistaken for graph row',lambda:rd.app(rd.neg(a),29,x,y),source_neg)
reject('union disjunction read as conjunction',lambda:both(cond),source_neg)
cap()
# Load only the inspected independent checker setup, never its top-level work.
setup=[]
for st in ast.parse(PINS['checker'][0].read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 setup.append(st)
ns={'__file__':str(PINS['checker'][0])};exec(compile(ast.Module(body=setup,type_ignores=[]),str(PINS['checker'][0]),'exec'),ns);replay=ns['ns']['replay']
proved={};metrics={}
for key in ['ops','domain','input_well','output_well','union']:
 cap();tick=time.monotonic();done,sizes,depths,counts=replay(data[key]);assert not counts.get('CODE_ALIAS_R00',0)
 proved[key]=done;metrics[key]={'templates':len(done),'all_rows':sum(len(t['proof'])for t in data[key]['templates']),'seconds':time.monotonic()-tick}
 if key in ROOTS:
  root=done[ROOTS[key]];seen=set();todo=[(root['name'],root['endpoint'])];calls=Counter();primitives=Counter()
  while todo:
   name,j=todo.pop()
   if(name,j)in seen:continue
   seen.add((name,j));r=done[name]['proof'][j];kind,args=r['rule'],r['args']
   if kind=='CALL':calls[args[0]]+=1;todo.append((args[0],done[args[0]]['endpoint']))
   elif kind=='MP':todo.extend((name,z)for z in args)
   elif kind=='GEN':todo.append((name,args[1]))
   else:primitives[kind]+=1
  assert {j for n,j in seen if n==root['name']}==set(range(len(root['proof'])))
  assert set(primitives)<={'R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218'}
  metrics[key].update(root_rows=len(root['proof']),reachable_rows=len(seen),literal_guards=len(root['disequalities']),reachable_calls=dict(calls),reachable_primitives=dict(primitives))
domain_guards=[]
def call(key,name,args):
 c=data[key];s=proved[key][name];assert not s['guards']and len(args)==len(s['parameters']);mapping=dict(zip(s['parameters'],args))
 @lru_cache(None)
 def visit(j):
  if j in mapping:return mapping[j]
  t=c['terms'][j];return num(t[1])if t[0]=='NUM'else mk(t[0],visit(t[1]),visit(t[2]))
 guards=[]
 for a,b in s['disequalities']:
  aa,bb=ts[visit(a)],ts[visit(b)];assert aa[0]==bb[0]=='NUM'and aa[1]!=bb[1];guards.append([aa[1],bb[1]])
 if key=='domain':assert len(guards)==5;domain_guards.append({'export':name,'args':[ts[x][1]for x in args],'guards':guards})
 return visit(s['output'])
def check_domains(c):
 check_domain_source(c);at=reader(c)
 for i,p in enumerate(c['proofs']):
  rows=[];deps=[];calls={}
  for j,r in enumerate(p['proof']):
   rule,args=r['rule'],r['args']
   if rule=='CALL':v=call(r['parent'],r['export'],tuple(at(z)for z in args));deps.append([]);calls[j]=r['parent']
   else:
    assert rule=='MP'and len(args)==2 and all(type(z)is int and 0<=z<j for z in args);a,v=pair(rows[args[0]]);assert a==rows[args[1]];deps.append(args)
   assert at(r['formula'])==v;rows.append(v)
  assert rows[-1]==expected_domains[i]
  seen=set();todo=[4]
  while todo:
   j=todo.pop()
   if j not in seen:seen.add(j);todo.extend(deps[j])
  assert seen==set(range(5))and {calls[j]for j in seen if j in calls}=={'ops','domain'}
check_domains(data['fields']);actual_domain_guards=copy.deepcopy(domain_guards)
native_neg=[]
for key in ROOTS:
 bad=copy.deepcopy(data[key]);bad['templates'][-1]['disequalities']=[];reject(key+' missing literal guards',lambda:replay(bad),native_neg);cap()
bad=copy.deepcopy(data['union']);bad['templates'][-1]['proof'][0]['rule']='ASSUME_ALPHA';reject('union unpaid alpha',lambda:replay(bad),native_neg)
for i in range(4):
 bad=copy.deepcopy(data['fields']);bad['proofs'][i]['proof'][2]['args'].reverse();reject(names[i]+' reversed MP',lambda:check_domains(bad),native_neg)
reject('collapsed domain guard',lambda:call('domain','domainFreshToProbe2',(num(29),num(29))),native_neg)
for key,(path,pin)in PINS.items():assert sha(path)==pin
cap()
report.update(status='INDEPENDENT_WHOLE_U_NON_P_FIELDS_SOURCE_NATIVE_PASS',inputs=inputs,canonical_C1_to_U_path=path if isinstance(path,list)else data['intake']['source_path']['to_literal_U9325_ast_child_path'],canonical_field_positions=canonical_ids,intermediate_field_positions=data['fields']['definitions']['old_fields'],whole_U_free_labels=sorted(free(canu)),same_universal_labels=[29,30],same_existential_witnesses=[31,32],whole_U_reconstructed_exactly=True,field_directions=['canonical->intermediate']*4+['intermediate->canonical']*5,expanded_grammar={'wells':rd.wells,'apps':rd.apps,'typed_domains':rd.domains,'Nb_occurrences':rd.nb_count},p_source_skeletons=p_shapes,P_proofs_replayed=False,native_metrics=metrics,domain_proofs=4,domain_rows=20,all_domain_rows_reachable=True,actual_domain_calls=actual_domain_guards,source_negative_controls=source_neg,native_negative_controls=native_neg,source_pool_terms=len(ts),seconds=time.monotonic()-START,scope='Independent exact source and finite native review of nine-field whole-U interface, four domain arrows, input/output Well and union suppliers. Full P subformulas preserved and their source skeletons checked; P proofs and enclosing whole-U proof are outside this audit. No machine or kernel claim.')
out=HERE/'independent-review.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:v for k,v in report.items()if k not in['inputs','expanded_grammar','native_metrics','actual_domain_calls','canonical_C1_to_U_path']},indent=2))
print('native_metrics',json.dumps({k:{a:b for a,b in v.items()if a not in['reachable_calls','reachable_primitives']}for k,v in metrics.items()}))
