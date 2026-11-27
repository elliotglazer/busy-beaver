"""Independent nearest-binder audit of pinned old C1/C2 formula DAGs.
Source evidence only. No native replay, producer import, or theorem acceptance.
"""
from pathlib import Path
from datetime import datetime,timezone
import ast,hashlib,json,time,traceback
START=time.monotonic();HERE=Path(__file__).resolve().parent;BASE=HERE.parent;W=BASE.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
OUT=HERE/'receipt-v2.json';DAG=HERE/'binding-dag-v2.json';assert not OUT.exists() and not DAG.exists()
report={'utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(Path(__file__))}
def budget():assert time.monotonic()-START<24.5,'bounded source analysis time cap'
def run():
 # Reuse only this reviewer's pinned raw-source reconstruction; stop before writes.
 src=BASE/'source_contracts.py';assert sha(src)=='c0d0d5f954d6e2bb3e3f730f088c93ecddfe30a45dce5762ca3fced81fedda8c'
 fn=next(n for n in ast.parse(src.read_text()).body if isinstance(n,ast.FunctionDef) and n.name=='run');keep=[]
 for st in fn.body:
  if isinstance(st,ast.Assign) and any(isinstance(x,ast.Name) and x.id=='terms' for x in st.targets):break
  keep.append(st)
 fn.name='raw_source_setup';fn.body=keep+[ast.Return(ast.Call(ast.Name('locals',ast.Load()),[],[]))]
 import copy
 env={'W':W,'HERE':BASE,'sha':sha,'ast':ast,'json':json,'copy':copy}
 exec(compile(ast.fix_missing_locations(ast.Module(body=[fn],type_ignores=[])),str(src),'exec'),env)
 sc=env['raw_source_setup']();g=sc['g'];terms=g['t'];mk=g['mk'];N=g['N'];Q=g['Q'];R=g['R'];I=g['I']
 ar,cr=g['ar'],g['cr'];ca,cb=g['ca'],g['cb'];old,spec=g['old'],g['spec'];f1,f2=g['f1'],g['f2']
 SIDS=[6617,6649,6716,6756,6798,6875,6941,7015,7161,7244,7355];TIDS=[297,329,396,436,478,555,621,695,841,924,1035]
 assert ca==[ar(j)for j in SIDS] and cb==[cr(j)for j in TIDS]
 assert g['p1']==ar(7385) and g['p2']==cr(1065)
 assert f1[7]==ar(7457) and f2[7]==cr(1111) and old==ar(18676) and spec==cr(4047)
 assert f1[3]==ar(7436) and f2[3]==cr(1071)
 report['source_inputs']=g['inputs'];report['source_setup_sha256']=sha(src)
 report['source_reader_sha256']='9d15f4b84a42a033834fb01e20d41af8c19727c4ac7b36486938ae5b71845a1c'
 # Entirely new binding algorithm: iterative formula validation/free-variable
 # dataflow, then context-sensitive de Bruijn DAG interning. No source g.fv,
 # source g.sub, or prior canonicalizer is used by these two algorithms.
 fvs={};tags={};validated=set()
 def var(j):
  assert type(j)is int and 0<=j<len(terms)
  r=terms[j];assert len(r)==2 and r[0]=='NUM' and type(r[1])is int and r[1]>0
  return r[1]
 def shape(j):
  assert type(j)is int and 0<=j<len(terms)
  r=terms[j];tag=r[0]
  if tag=='NUM':assert len(r)==2 and type(r[1])is int and r[1]==1;return ('FALSE',())
  assert tag in ('R','I','Q'),'non-positive or primitive-E constructor'
  assert len(r)==3 and all(type(x)is int and 0<=x<j for x in r[1:])
  if tag=='R':var(r[1]);var(r[2]);return (tag,())
  if tag=='Q':var(r[1]);return (tag,(r[2],))
  return (tag,(r[1],r[2]))
 def source_fv(root):
  stack=[(root,False)]
  while stack:
   j,ready=stack.pop()
   if j in fvs:continue
   tag,children=shape(j);r=terms[j]
   if not ready and children:
    stack.append((j,True));stack.extend((c,False)for c in children if c not in fvs);continue
   if tag=='FALSE':value=frozenset()
   elif tag=='R':value=frozenset((var(r[1]),var(r[2])))
   elif tag=='I':value=fvs[r[1]]|fvs[r[2]]
   else:value=fvs[r[2]]-{var(r[1])}
   fvs[j]=value;tags[j]=tag;validated.add(j)
   assert len(validated)<50000,'source validation node cap'
  return fvs[root]
 canon_nodes=[];intern={};digests=[];memo={};contexts=set();max_depth=0;checks=[]
 def put(row):
  if row in intern:return intern[row]
  assert len(canon_nodes)<49999,'canonical node cap'
  i=len(canon_nodes);intern[row]=i;canon_nodes.append(row)
  # Hash is a portable fingerprint only; equality is exact interned DAG equality.
  if row[0]=='I':wire=['I',digests[row[1]],digests[row[2]]]
  elif row[0]=='Q':wire=['Q',digests[row[1]]]
  else:wire=row
  digests.append(hashlib.sha256(json.dumps(wire,separators=(',',':')).encode()).hexdigest());return i
 def context(j,bindings):return (j,tuple((v,d)for v,d in bindings if v in fvs[j]))
 def canon(root):
  nonlocal max_depth
  source_fv(root);key=(root,());stack=[(key,False)]
  while stack:
   key,ready=stack.pop()
   if key in memo:continue
   j,bound=key;r=terms[j];tag=tags[j]
   if key not in contexts:
    contexts.add(key);assert len(contexts)<50000,'source DAG/context cap'
    if len(contexts)%128==0:budget()
   children=[]
   if tag=='I':children=[context(r[1],bound),context(r[2],bound)]
   elif tag=='Q':
    v=var(r[1]);new=tuple(sorted([(x,d+1)for x,d in bound if x!=v]+[(v,0)]))
    children=[context(r[2],new)]
   if not ready and children:
    stack.append((key,True));stack.extend((c,False)for c in children if c not in memo);continue
   if tag=='FALSE':row=('F',1)
   elif tag=='R':
    scope=dict(bound)
    def occurrence(v):
     nonlocal max_depth
     if v in scope:max_depth=max(max_depth,scope[v]);return ('bound',scope[v])
     return ('free',v)
    row=('R',occurrence(var(r[1])),occurrence(var(r[2])))
   elif tag=='I':row=('I',memo[children[0]],memo[children[1]])
   else:row=('Q',memo[children[0]])
   memo[key]=put(row)
  return memo[(root,())]
 def check(name,left,right,sourcepos,targetpos,expected_free):
  before=len(contexts);a,b=canon(left),canon(right);lf,rf=source_fv(left),source_fv(right)
  entry={'name':name,'source_position':sourcepos,'target_position':targetpos,'source_free_labels':sorted(lf),'target_free_labels':sorted(rf),'canonical_source':a,'canonical_target':b,'canonical_equal':a==b,'fingerprint_sha256':digests[a]if a==b else[digests[a],digests[b]],'new_contexts':len(contexts)-before}
  checks.append(entry);report['comparisons']=checks
  assert lf==rf==set(expected_free),(name,'literal free labels')
  assert a==b,(name,'nearest-binder mismatch')
 for k,(a,b)in enumerate(zip(ca,cb)):check('Gamma'+str(k),a,b,SIDS[k],TIDS[k],[1,17])
 check('P0',g['p1'],g['p2'],7385,1065,[1,17])
 check('output_PT',f1[7],f2[7],7457,1111,[1,42])
 check('input_PS_opposite_direction',f2[3],f1[3],1071,7436,[1,40])
 check('whole_U',old,spec,18676,4047,[1,27])
 positive_context_count=len(contexts);positive_nodes=len(canon_nodes);positive_validated=len(validated)
 # Algorithm controls distinguish nearest binding from binder spelling, and
 # free labels and falsehood from relation arguments. These are source edits.
 negative=[]
 def reject(name,fn):
  budget()
  try:fn()
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
  else:raise AssertionError('binding corruption accepted: '+name)
 def eq(a,b):assert canon(a)==canon(b)
 def neq(a,b):assert canon(a)!=canon(b)
 shadow_a=Q(8,Q(8,R(8,7)));shadow_b=Q(9,Q(10,R(10,7)));eq(shadow_a,shadow_b)
 assert source_fv(shadow_a)==source_fv(shadow_b)=={7}
 reject('nearest binder replaced by outer binder',lambda:eq(shadow_a,Q(9,Q(10,R(9,7)))))
 reject('unused outer quantifier removed',lambda:eq(shadow_a,Q(10,R(10,7))))
 # g.sub is used to manufacture adversarial inputs, not by the binding checker.
 reject('free ambient17 changed18',lambda:eq(ca[0],g['sub'](ca[0],17,18)))
 reject('literal free relation label1 changed18',lambda:eq(ca[0],g['sub'](ca[0],1,18)))
 reject('raw C2 free22 silently identified with specialized free27',lambda:eq(g['old2'],spec))
 reject('Gamma0 parameter App negated',lambda:eq(ca[0],ca[1]))
 reject('Gamma2 union changed to intersection',lambda:eq(ca[2],ca[3]))
 reject('Gamma6 x-x changed to y-y',lambda:eq(ca[6],ca[7]))
 reject('Gamma8 edge changed to Gamma9 edge',lambda:eq(ca[8],ca[9]))
 def conj(items):
  result=items[-1]
  for item in reversed(items[:-1]):result=g['AND'](item,result)
  return result
 reject('P0 first two conjuncts exchanged',lambda:eq(g['p1'],conj([ca[1],ca[0]]+ca[2:])))
 reject('output PT silently identified with input PS',lambda:eq(f1[7],f1[3]))
 # Same-FV capture edit: introduce output22 before its parameter22 is moved.
 def rp(a,s,b):return g['AD'](a,g['AD'](s,I(g['WELL'](a,s),b)))
 j=ca[2]
 for row,support in [(20,12),(22,31)]:
  _,_,j=g['alld'](j,row);_,_,j=g['alld'](j,support);well,j=g['im'](j);assert well==g['WELL'](row,support)
 _,body27=g['ex'](j);captured=g['EX'](22,g['sub'](body27,27,22))
 wrong_capture=rp(20,12,rp(22,31,captured));assert source_fv(wrong_capture)==source_fv(ca[2])
 reject('early output27-to22 captures still-bound parameter22',lambda:eq(ca[2],wrong_capture))
 _,_,j=g['alld'](ca[0],20);_,_,j=g['alld'](j,12);well,packet=g['im'](j)
 reversed_guard=g['AD'](20,g['AD'](12,I(packet,well)))
 reject('implication guard reversed',lambda:eq(ca[0],reversed_guard))
 dropped_guard=g['AD'](20,g['AD'](12,packet))
 reject('parameter Well guard omitted',lambda:eq(ca[0],dropped_guard))
 inner=sc['expected']['Gamma0Source'];_,body=g['ex'](inner);_,payload=g['both'](body)
 reject('output domain omitted',lambda:eq(inner,g['EX'](28,payload)))
 reject('falsehood confused with relation(1,1)',lambda:eq(N(1),R(1,1)))
 reject('false constant replaced by literal0',lambda:canon(I(ca[0],N(0))))
 reject('primitive E accepted',lambda:canon(mk('E',N(2),N(3))))
 reject('R argument replaced by a formula',lambda:canon(mk('R',N(2),I(N(1),N(1)))))
 # Positive RawR allows label1 as a variable/binder; its occurrences inside R
 # remain distinct from falsehood NUM1 in formula position.
 q1=Q(1,I(R(1,2),N(1)));q3=Q(3,I(R(3,2),N(1)));eq(q1,q3)
 assert source_fv(q1)==source_fv(q3)=={2}
 reject('zero quantifier binder accepted',lambda:canon(Q(0,R(2,3))))
 reject('zero first R operand accepted',lambda:canon(R(0,2)))
 reject('zero second R operand accepted',lambda:canon(R(2,0)))
 reject('R00 accepted as positive RawR',lambda:canon(R(0,0)))
 budget();assert len(contexts)<50000 and len(canon_nodes)<50000
 payload={'format':'independent-nearest-binder-dag-v1','nodes':canon_nodes,'comparison_roots':{x['name']:[x['canonical_source'],x['canonical_target']]for x in checks},'conventions':{'F':['F',1],'R':'R with ordered occurrence tokens (bound, nearest de Bruijn depth) or (free, literal numeric label)','I':'ordered implication child IDs','Q':'one quantifier child ID; binder spelling removed, binder depth retained'},'scope':'Source equality evidence only; no proof rule, native theorem, or kernel acceptance.'}
 raw=(json.dumps(payload,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
 DAG.open('xb').write(raw)
 report.update(status='INDEPENDENT_WHOLE_SOURCE_BINDING_PASS',domain_correction={'prior_checker_sha256':sha(HERE/'review.py'),'prior_receipt_sha256':sha(HERE/'receipt.json'),'change':'v1 incorrectly allowed zero variable labels and rejected binder1. v2 requires strictly positive R/Q labels, permits Q1, and separately preserves false NUM1 in formula position. Actual pinned source comparisons are unchanged; v1 is preserved.','prior_success_seconds':0.2430995999602601},algorithm='Iterative positive-formula DAG validation and FV dataflow, followed by iterative nearest-binder/de-Bruijn DAG interning with memo key (source node, relevant nearest-bound free-label depths). Exact DAG identities establish equality; Merkle hashes are fingerprints only.',comparisons=checks,positive_contexts=positive_context_count,all_contexts_including_controls=len(contexts),positive_canonical_nodes=positive_nodes,all_canonical_nodes=len(canon_nodes),positive_validated_formula_nodes=positive_validated,max_debruijn_index=max_depth,positive_shadowing_control=True,label1_binding_alpha_positive_control=True,negative_controls=negative,dag_sha256=hashlib.sha256(raw).hexdigest(),dag_bytes=len(raw),serialized_terms=len(canon_nodes),source_node_pool=len(terms),native_replays=0,proof_generation=False,elapsed_seconds=time.monotonic()-START,independence='New binding algorithm authored here; reused pinned independently authored raw-source ancestry only. Historical acceptance records read by that setup are source cross-checks, not premises for equality or proofs. No producer checker or root canonicalizer imported.',scope='All11 Gamma clauses, full P0, output PT, whole old U, and opposite-direction input PS source binding equality only. Literal free labels and fixed false1 in formula position checked. Generic positive RawR requires all R operands and Q binders >0; Q1 is valid and has an alpha-positive control. Primitive E rejected. No native/theorem/kernel acceptance or calculus/theory/machine equivalence claim.')
try:run()
except Exception as e:report.update(status='SOURCE_BINDING_FAILED_OR_CAP_REACHED_NOT_ACCEPTED',error=repr(e),traceback=traceback.format_exc(limit=8),elapsed_seconds=time.monotonic()-START)
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576;OUT.open('xb').write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in('source_inputs','comparisons')},indent=2))
