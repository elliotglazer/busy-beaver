"""Independent bounded source reconstruction and native audit of input-P Well."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory'
OUT=HERE/'review.json';assert not OUT.exists()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
PINS={
 'candidate':(W/'lanes/integration/q-input-p-well/native-enclosing-input-p-well-certificate.json','58e1a9e0c39c54299237cc72f1ed58ac00af3b705e8f0ae81c4c9d2f5b286fd3'),
 'canonical':(K/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'),
 'whole_u':(E/'native-canonical-u-existsupport4097-to32-linked-certificate.json','ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7'),
 'fields':(E/'native-canonical-u-four-domain-arrows-certificate.json','d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148'),
 'intake':(W/'lanes/integration/q-canonical-input-p-enclosing/enclosing-input-p-intake.json','26c524f2f972c11b5bf4c5863bd69750dd720f1d706d95e4e3e584d05a84bdb4'),
 'parent':(K/'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'),
 'base':(M/'native-r-only-library-q218.json','3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'),
 'checker':(M/'check-native-library-q218.py','b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'),
 'native_reader':(E/'review_native_implication_transport.py','e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'),
 'source_audit':(K/'q218-logical-delta-audit.json','a2583eccf6b374f3a90bdde22216e2d537fa88e3efe3bd3b72fb30829b8fcc29')}
report={'utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(Path(__file__))};inputs={};docs={}
def budget():assert time.monotonic()-START<24,'bounded review deadline'
try:
 for key,(p,pin) in PINS.items():
  raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
  inputs[key]={'path':str(p.relative_to(W)).replace('\\','/'),'sha256':pin,'bytes':len(raw)}
  if p.suffix=='.json':
   docs[key]=json.loads(raw);n=len(docs[key].get('terms',[]));assert n<50000;inputs[key]['terms']=n
 # A new shared source DAG. No producer or other source-reader code is imported.
 ts=[];pool={}
 def mk(*t):
  if t not in pool:pool[t]=len(ts);ts.append(t)
  return pool[t]
 num=lambda v:mk('NUM',v);F=num(1);I=lambda a,b:mk('I',a,b);Q=lambda v,b:mk('Q',num(v),b);R=lambda a,b:mk('R',num(a),num(b))
 def reader(c):
  @lru_cache(None)
  def get(j):
   t=c['terms'][j]
   if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0;return num(t[1])
   assert t[0]in('I','Q','R','E')and len(t)==3 and all(type(k)is int and 0<=k<j for k in t[1:])
   return mk(t[0],get(t[1]),get(t[2]))
  return get
 readers={k:reader(c)for k,c in docs.items()if 'terms'in c}
 def pair(j,tag='I'):t=ts[j];assert t[0]==tag;return t[1:]
 def neg(j):a,b=pair(j);assert b==F;return a
 def both(j):a,b=pair(neg(j));return a,neg(b)
 def qread(j):v,b=pair(j,'Q');assert ts[v][0]=='NUM';return ts[v][1],b
 def typed_all(j,v):w,b=qread(j);assert v==w;return pair(b)
 def typed_ex(j,v):w,b=qread(neg(j));assert v==w;return both(neg(b))
 @lru_cache(None)
 def free(j):
  t=ts[j]
  if t[0]=='NUM':assert j==F;return frozenset()
  if t[0]in('R','E'):assert all(ts[v][0]=='NUM'for v in t[1:]);return frozenset(ts[v][1]for v in t[1:])
  if t[0]=='I':return free(t[1])|free(t[2])
  assert t[0]=='Q';return free(t[2])-{ts[t[1]][1]}
 captures=[]
 @lru_cache(None)
 def subst(j,x,y):
  if x==y or x not in free(j):return j
  t=ts[j]
  if t[0]in('R','E'):return mk(t[0],*[num(y if ts[v][1]==x else ts[v][1])for v in t[1:]])
  if t[0]=='I':return I(subst(t[1],x,y),subst(t[2],x,y))
  z,b=qread(j);assert z!=x
  # Only the requested fresh outer labels are permitted, no silent alpha repair.
  if z==y:captures.append((x,y,z));raise AssertionError('outer substitution capture')
  return Q(z,subst(b,x,y))
 def ufields(j):
  dr,j=typed_all(j,29);ds,j=typed_all(j,30);well,j=pair(j);p,j=pair(j)
  dt,j=typed_ex(j,31);du,j=typed_ex(j,32);w,j=both(j);pout,union=both(j)
  return dr,ds,well,p,dt,du,w,pout,union
 def pfields(j):
  v,b=qread(j);dr,j=pair(b);w,b=qread(j);ds,j=pair(b);well,j=pair(j);subset,p0=pair(j)
  return v,w,dr,ds,well,subset,p0
 cx,cu,cf,ci=(readers[k]for k in('canonical','whole_u','fields','intake'))
 canonical=docs['canonical'];assert canonical['roots']['X0Composition_X17']==9457
 # Derive a path from the actual C1 root. Verify the published path separately.
 def find_path(c,root,target):
  todo=[(root,[])];seen=set()
  while todo:
   j,path=todo.pop()
   if j==target:return path
   if j in seen:continue
   seen.add(j);t=c['terms'][j]
   if t[0]in('I','Q'):
    for side in(2,1):todo.append((t[side],path+[side]))
  raise AssertionError('selected U absent from C1')
 path=find_path(canonical,9457,9325)
 assert path==docs['intake']['source_path_to_canonical_u']
 raw_canonical_fields=ufields(cx(9325))
 whole=docs['whole_u'];whole_out=cu(whole['output']);_,source_u=pair(whole_out)
 assert source_u==cu(whole['definitions']['OutputWholeU'])
 assert cu(whole['proof'][whole['endpoint']]['formula'])==whole_out
 raw_intermediate_fields=ufields(source_u)
 P=raw_canonical_fields[3];T=raw_intermediate_fields[3]
 assert P==cx(8084)and T==cf(1842)
 assert raw_canonical_fields==tuple(cx(j)for j in(723,728,3209,8084,1006,1011,4246,9292,9301))
 assert raw_intermediate_fields==tuple(cf(j)for j in docs['fields']['definitions']['old_fields'])
 cp,mp=pfields(P),pfields(T);assert cp[:2]==(31,32)and mp[:2]==(26,27)
 assert cp[4]==cx(4246)and mp[4]==cf(307)
 # Perform the real enclosing binder changes, and separately the selected-field substitution.
 v,b=qread(P);first=Q(26,subst(b,31,26));v,b=qread(first);d,inner=pair(b)
 w,b=qread(inner);assert w==32;aligned=Q(v,I(d,Q(27,subst(b,32,27))))
 A=mp[4];B=subst(subst(cx(4246),31,26),32,27)
 assert pfields(aligned)[4]==B and not captures
 assert free(A)==free(B)=={1,26,27}and free(P)==free(T)==free(aligned)=={1,29}
 assert A!=B and ci(docs['intake']['definitions']['well_contravariant_required'])==I(A,B)
 assert ci(docs['intake']['definitions']['IntermediateWell307'])==A
 assert ci(docs['intake']['definitions']['RetainedCanonicalWell'])==B
 # Parse the complete Well/Pair/Sing/Dbl/Nb grammar with every typed domain.
 class Grammar:
  def __init__(self):self.domains=[];self.witnesses=[];self.nb_count=0
  def iff(self,j):a,b=both(j);x,y=pair(a);assert pair(b)==(y,x);return x,y
  def atom(self,j,a,b):assert ts[j]==('R',num(a),num(b))
  def domain(self,j,row):
   p,b=qread(j);assert p not in(1,row);a,b=pair(b);self.atom(a,1,p);self.atom(b,row,p);self.domains.append([row,p])
  def alld(self,j):v,b=qread(j);d,b=pair(b);self.domain(d,v);return v,b
  def exd(self,j):v,b=qread(neg(j));d,b=both(neg(b));self.domain(d,v);self.witnesses.append(v);return v,b
  def nb(self,j,x,y):
   a,b=both(j);p,a=qread(a);q,b=qread(b);assert p==q==4096 and p not in(x,y)
   u,v=self.iff(a);self.atom(u,x,p);self.atom(v,y,p)
   u,v=self.iff(b);self.atom(u,p,x);self.atom(v,p,y);self.nb_count+=1
  def sing(self,j,x,s):
   v,b=self.alld(j);assert v not in(1,x,s);a,b=self.iff(b);self.atom(a,s,v);self.nb(b,v,x)
  def dbl(self,j,x,y,s):
   v,b=self.alld(j);assert v not in(1,x,y,s);a,b=self.iff(b);self.atom(a,s,v)
   a,b=pair(b);self.nb(neg(a),v,x);self.nb(b,v,y)
  def pair(self,j,x,y,p):
   s,j=self.exd(j);t,j=self.exd(j);assert s!=t and not({s,t}&{1,x,y,p})
   a,b=both(j);b,c=both(b);self.sing(a,x,s);self.dbl(b,x,y,t);self.dbl(c,s,t,p)
  def well(self,j,r,s):
   p,b=self.alld(j);x,b=self.alld(b);y,b=self.alld(b);assert len({1,r,s,p,x,y})==6
   condition,out=pair(b);membership,ordered_pair=both(condition);self.atom(membership,r,p);self.pair(ordered_pair,x,y,p)
   sx,sy=both(out);self.atom(sx,s,x);self.atom(sy,s,y);return [p,x,y]
 grammar={}
 for key,node in [('intermediate',A),('retained_canonical',B)]:
  rd=Grammar();binders=rd.well(node,26,27)
  grammar[key]={'outer_member_binders':binders,'typed_domains':rd.domains,'shared_pair_witnesses':rd.witnesses,'full_Nb_occurrences':rd.nb_count}
 assert grammar['intermediate']['outer_member_binders']==[28,29,30]
 assert grammar['retained_canonical']['outer_member_binders']==[33,34,35]
 assert grammar['intermediate']['full_Nb_occurrences']==grammar['retained_canonical']['full_Nb_occurrences']==5
 par,base,c=(docs[k]for k in('parent','base','candidate'))
 assert len(base['templates'])==95 and len(par['templates'])==97
 assert par['templates'][:95]==base['templates']and par['terms'][:len(base['terms'])]==base['terms']
 NAME='canonicalInputPIntermediateWell307ToRetainedCanonicalWell'
 expected_defs={'IntermediateWell307':A,'RetainedCanonicalWell':B,'OriginalCanonicalWell4246':cx(4246)}
 def check_source(q):
  get=reader(q)
  assert q['format']=='native-enclosing-input-p-well-v1'
  assert q['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
  for field,key in [('canonical_X0_pin','canonical'),('source_U_pin','whole_u'),('field_intake_pin','fields'),('enclosing_intake_pin','intake'),('parent_certificate_sha256','parent')]:assert q[field]==PINS[key][1]
  assert q['source_positions']=={'original_input_p':8084,'intermediate_input_p':1842,'original_well':4246,'intermediate_well':307,'outer_substitutions':[[31,26],[32,27]]}
  assert len(q['templates'])==98 and q['templates'][:97]==par['templates']and q['terms'][:len(par['terms'])]==par['terms']
  assert {key:get(j)for key,j in q['definitions'].items()}==expected_defs
  r=q['templates'][-1];assert q['roots']==[NAME]==[r['name']]
  assert not r['parameters']and not r['guards']and get(r['output'])==I(A,B)
  assert get(r['proof'][r['endpoint']]['formula'])==I(A,B)
  assert len(r['disequalities'])==96
  assert all(q['terms'][x][0]==q['terms'][y][0]=='NUM'and q['terms'][x][1]!=q['terms'][y][1]for x,y in r['disequalities'])
  return r
 root=check_source(c);budget();source_controls=[]
 def source_negative(label,edit):
  q=copy.deepcopy(c);edit(q)
  try:check_source(q)
  except(AssertionError,KeyError,IndexError,TypeError,ValueError):source_controls.append(label)
  else:raise AssertionError('source corruption accepted: '+label)
 for label,edit in[
  ('changed canonical source pin',lambda q:q.__setitem__('canonical_X0_pin','0'*64)),
  ('wrong source field coordinate',lambda q:q['source_positions'].__setitem__('original_well',5288)),
  ('nearby same-alpha endpoint substituted',lambda q:q['definitions'].__setitem__('RetainedCanonicalWell',q['definitions']['IntermediateWell307'])),
  ('outer substitutions omitted',lambda q:q['definitions'].__setitem__('RetainedCanonicalWell',q['definitions']['OriginalCanonicalWell4246'])),
  ('unconditional Well claimed',lambda q:q['templates'][-1].__setitem__('output',q['definitions']['RetainedCanonicalWell'])),
  ('open order premise added',lambda q:q['templates'][-1].__setitem__('guards',[[0,1]])),
  ('parent template changed',lambda q:q['templates'][0].__setitem__('output',q['definitions']['IntermediateWell307']))]:source_negative(label,edit)
 def reverse(q):
  t=q['terms'][q['templates'][-1]['output']];q['terms'].append(['I',t[2],t[1]]);q['templates'][-1]['output']=len(q['terms'])-1
 source_negative('contravariant direction reversed',reverse)
 def wrong_grammar(label,node):
  try:Grammar().well(node,26,27)
  except(AssertionError,KeyError,IndexError,TypeError,ValueError):source_controls.append(label)
  else:raise AssertionError('grammar corruption accepted: '+label)
 wrong_grammar('atomic stand-in with the same free labels',I(R(26,27),R(1,26)))
 wrong_grammar('relation and support roles exchanged',subst(subst(subst(A,26,4000),27,26),4000,27))
 # Replay actual native parent libraries and the entire saved candidate.
 checker=PINS['checker'][0];setup=[]
 for st in ast.parse(checker.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  setup.append(st)
 env={'__file__':str(checker)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(checker),'exec'),env)
 replay=env['ns']['replay'];replays={}
 for key in('base','parent','candidate'):
  budget();started=time.monotonic();done,sizes,depths,counts=replay(docs[key]);elapsed=time.monotonic()-started
  assert len(done)=={'base':95,'parent':97,'candidate':98}[key] and not counts.get('CODE_ALIAS_R00',0)
  replays[key]={'templates':len(done),'seconds':elapsed,'rows':sum(len(s['proof'])for s in done.values()),'rule_counts':dict(counts)}
 # Traverse only paid, consumed proof rows through actual CALL/MP/GEN edges.
 seen=set();todo=[(NAME,root['endpoint'])];calls=Counter();primitives=Counter()
 while todo:
  name,j=todo.pop()
  if(name,j)in seen:continue
  seen.add((name,j));r=done[name]['proof'][j];kind=r['rule'];args=r['args']
  if kind=='CALL':target=args[0];calls[target]+=1;todo.append((target,done[target]['endpoint']))
  elif kind=='MP':todo.extend((name,p)for p in args)
  elif kind=='GEN':todo.append((name,args[1]))
  else:primitives[kind]+=1
 assert sum(name==NAME for name,j in seen)==len(root['proof'])==9252
 assert not(set(primitives)-{'R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218'})
 native_controls=[]
 def native_negative(label,edit):
  budget();q=copy.deepcopy(c);edit(q)
  try:replay(q)
  except(AssertionError,KeyError,IndexError,TypeError,ValueError):native_controls.append(label)
  else:raise AssertionError('native corruption accepted: '+label)
 for label,edit in[
  ('first required literal guard deleted',lambda q:q['templates'][-1]['disequalities'].pop(0)),
  ('last required literal guard deleted',lambda q:q['templates'][-1]['disequalities'].pop()),
  ('unconditional output',lambda q:q['templates'][-1].__setitem__('output',q['definitions']['RetainedCanonicalWell'])),
  ('invented raw SUBST rule',lambda q:q['templates'][-1]['proof'][0].__setitem__('rule','SUBST')),
  ('circular native CALL',lambda q:next(r for r in q['templates'][-1]['proof']if r['rule']=='CALL')['args'].__setitem__(0,NAME)),
  ('future MP premise',lambda q:next(r for r in q['templates'][-1]['proof']if r['rule']=='MP')['args'].__setitem__(0,len(q['templates'][-1]['proof']))),
  ('forward GEN premise',lambda q:next(r for r in q['templates'][-1]['proof']if r['rule']=='GEN')['args'].__setitem__(1,len(q['templates'][-1]['proof']))),
  ('primitive old GATE name restored',lambda q:next(r for s in q['templates']for r in s['proof']if r['rule']=='GATE_Q218').__setitem__('rule','GATE'))]:native_negative(label,edit)
 budget()
 report.update(status='INDEPENDENT_ENCLOSING_INPUT_P_WELL_SOURCE_NATIVE_AND_CONSUMPTION_PASS',certificate_sha256=PINS['candidate'][1],inputs=inputs,exact_export=NAME,source_path_to_u=path,source_positions={'canonical_root':9457,'canonical_U':9325,'canonical_input_P':8084,'canonical_Well':4246,'intermediate_input_P':1842,'intermediate_Well':307},direction='intermediate Well307 implies S(S(canonical Well4246,31,26),32,27)',free_labels=[1,26,27],captures=captures,grammar=grammar,exact_intake_match=True,unchanged_parent_templates=97,root_rows=len(root['proof']),reachable_root_rows=9252,reachable_rows_across_templates=len(seen),reachable_native_calls=dict(calls),reachable_primitives=dict(primitives),literal_guards=len(root['disequalities']),open_order_guards=0,formula_parameters=0,replays=replays,source_negative_controls=source_controls,native_negative_controls=native_controls,metadata_findings=[],source_DAG_comparison_nodes=len(ts),scope='One exact finite native Well implication. The source U and field artifacts locate formulas; their larger proofs are not re-audited here. No full input-P/P0/U/X0, literal-machine or kernel theorem.',elapsed_seconds=time.monotonic()-START)
except Exception as exc:
 report.update(status='BOUNDED_REVIEW_FAILED_NOT_ACCEPTED',error=repr(exc),traceback=traceback.format_exc(limit=5),elapsed_seconds=time.monotonic()-START)
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with OUT.open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in('inputs','reachable_native_calls','replays')},indent=2))
