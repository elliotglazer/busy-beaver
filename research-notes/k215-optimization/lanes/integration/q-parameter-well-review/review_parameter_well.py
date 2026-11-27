"""Independent bounded source reconstruction and one saved native proof replay."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime, timezone
import ast, copy, hashlib, json, time
START=time.monotonic()
W=Path(__file__).resolve().parents[3]
E=W/'lanes/equality-seed/full-q-n-calculus'
K=W/'lanes/k-schema/viable-alternative'
M=W/'lanes/logical-basis/bb195-metatheory'
PINS={
 'candidate':(E/'native-canonical-u-input-p-gamma01-parameter-well-certificate.json','3a4b63abe90d905b1e22065bd956d9ad968142dd45959f5b1f9e178ec386a375'),
 'whole_u':(E/'native-canonical-u-existsupport4097-to32-linked-certificate.json','ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7'),
 'fields':(E/'native-canonical-u-four-domain-arrows-certificate.json','d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148'),
 'canonical':(K/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'),
 'intake':(E/'canonical-input-p-p0-source-intake.json','a0e3fad7dd2ec7f5bff5d6b370597bc290d7f5eb5609fcbf691d147ebe01107d'),
 'parent':(K/'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'),
 'native_base':(M/'native-r-only-library-q218.json','3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'),
 'source_audit':(K/'q218-logical-delta-audit.json','a2583eccf6b374f3a90bdde22216e2d537fa88e3efe3bd3b72fb30829b8fcc29'),
 'checker':(M/'check-native-library-q218.py','b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'),
 'native_reader':(E/'review_native_implication_transport.py','e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'),
}
inputs={}; data={}
for k,(p,pin) in PINS.items():
 raw=p.read_bytes(); assert len(raw)<3*1048576
 assert hashlib.sha256(raw).hexdigest()==pin,(k,'pin mismatch')
 inputs[k]={'path':str(p.relative_to(W)),'sha256':pin,'bytes':len(raw)}
 if p.suffix=='.json':
  data[k]=json.loads(raw)
  assert len(data[k].get('terms',[]))<50000
# A fresh shared DAG is used solely to compare source syntax. No producer code runs.
ts=[]; pool={}
def mk(*t):
 if t not in pool: pool[t]=len(ts); ts.append(t)
 return pool[t]
def num(v):return mk('NUM',v)
F=num(1)
def imp(a,b):return mk('I',a,b)
def quant(v,a):return mk('Q',num(v),a)
def load_dag(c):
 out=[]
 for j,t in enumerate(c['terms']):
  if t[0] in ('NUM','VAR'):z=tuple(t)
  else:
   assert t[0] in ('I','Q','R','E') and all(type(i)is int and 0<=i<j for i in t[1:])
   z=(t[0],out[t[1]],out[t[2]])
  out.append(mk(*z))
 return out
maps={k:load_dag(c)for k,c in data.items()if 'terms'in c}
def at(k,j):return maps[k][j]
def pair(j,tag='I'):
 t=ts[j];assert t[0]==tag;return t[1:]
def both(j):
 x,f=pair(j);assert f==F
 a,nb=pair(x);b,f=pair(nb);assert f==F;return a,b
def all_d(j,v):
 z,b=pair(j,'Q');assert z==num(v);return pair(b)
def ex_d(j,v):
 q,f=pair(j);assert f==F
 z,nb=pair(q,'Q');assert z==num(v)
 b,f=pair(nb);assert f==F;return both(b)
def fields(j):
 dr,j=all_d(j,29);ds,j=all_d(j,30);ws,j=pair(j);ps,j=pair(j)
 dt,j=ex_d(j,31);du,j=ex_d(j,32);wt,j=both(j);pt,union=both(j)
 return [dr,ds,ws,ps,dt,du,wt,pt,union]
def p_parts(j):
 r,_=pair(j,'Q');r=ts[r][1];dr,j=all_d(j,r)
 s,_=pair(j,'Q');s=ts[s][1];ds,j=all_d(j,s)
 well,j=pair(j);subset,p0=pair(j);return(r,s,dr,ds,well,subset,p0)
def conjuncts(j):
 out=[]
 for _ in range(10):a,j=both(j);out.append(a)
 return out+[j]
@lru_cache(None)
def free(j):
 t=ts[j]
 if t[0]=='NUM':assert j==F;return frozenset()
 if t[0]in('R','E'):
  assert all(ts[v][0]=='NUM'for v in t[1:]);return frozenset(ts[v][1]for v in t[1:])
 if t[0]=='I':return free(t[1])|free(t[2])
 assert t[0]=='Q'and ts[t[1]][0]=='NUM';return free(t[2])-{ts[t[1]][1]}
@lru_cache(None)
def labels(j):
 t=ts[j]
 if t[0]=='NUM':return frozenset()
 if t[0]in('R','E'):return frozenset(ts[v][1]for v in t[1:])
 if t[0]=='I':return labels(t[1])|labels(t[2])
 return labels(t[2])|{ts[t[1]][1]}
source_captures=[]
@lru_cache(None)
def replace_free(j,x,y):
 if x==y or x not in free(j):return j
 t=ts[j]
 if t[0]in('R','E'):return mk(t[0],*[num(y if ts[v][1]==x else ts[v][1])for v in t[1:]])
 if t[0]=='I':return imp(replace_free(t[1],x,y),replace_free(t[2],x,y))
 assert t[0]=='Q';z=ts[t[1]][1];b=t[2]
 assert z!=x
 if z==y:
  fresh=1+max(labels(b)|{x,y});source_captures.append([x,y,z,fresh])
  b=replace_free(b,z,fresh);z=fresh
 return quant(z,replace_free(b,x,y))
@lru_cache(None)
def alpha_normal(j,ctx=()):
 t=ts[j]
 if t[0]=='NUM':assert j==F;return('F',)
 if t[0]in('R','E'):
  return(t[0],*[(('bound',ctx.index(ts[v][1]))if ts[v][1]in ctx else('free',ts[v][1]))for v in t[1:]])
 if t[0]=='I':return('I',alpha_normal(t[1],ctx),alpha_normal(t[2],ctx))
 assert t[0]=='Q';return('Q',alpha_normal(t[2],(ts[t[1]][1],)+ctx))
u=data['whole_u']; d=data['fields']; x=data['canonical']; intake=data['intake']; c=data['candidate']; par=data['parent']
old_u=at('whole_u',u['definitions']['OutputWholeU']); new_u=at('canonical',9325)
# Follow the complete C1 definition, rather than accepting a detached U label.
j=at('canonical',9457)
for side in intake['source_path']['to_literal_U9325_ast_child_path']:
 assert side in (1,2)and ts[j][0]in('I','Q');j=ts[j][side]
assert j==new_u
old_f,new_f=fields(old_u),fields(new_u)
assert old_f==[at('fields',j)for j in d['definitions']['old_fields']]
assert new_f==[at('canonical',j)for j in(723,728,3209,8084,1006,1011,4246,9292,9301)]
cp,mp=p_parts(new_f[3]),p_parts(old_f[3]);assert cp[:2]==(31,32)and mp[:2]==(26,27)
assert cp[-1]==at('canonical',8078)and mp[-1]==at('fields',1836)
common=replace_free(cp[-1],31,26);assert replace_free(common,32,27)==common
cg=conjuncts(common)[:2];tg=conjuncts(mp[-1])[:2]
assert cg==[replace_free(at('canonical',i),31,26)for i in(7146,7178)]
assert tg==[at('fields',i)for i in(793,825)]
def align_prefix(j):
 v,b=pair(j,'Q');assert v==num(33)
 guard,rest=pair(replace_free(b,33,28));v,b=pair(rest,'Q');assert v==num(34)
 return quant(28,imp(guard,quant(29,replace_free(b,34,29))))
def input_well(j):
 _,j=all_d(j,28);_,j=all_d(j,29);well,_=pair(j);return well
pg=list(map(align_prefix,cg));A=input_well(tg[0]);B=input_well(pg[0])
assert A==input_well(tg[1])==at('fields',542)
assert B==input_well(pg[1])==replace_free(replace_free(at('canonical',5288),33,28),34,29)
assert A!=B and free(A)==free(B)=={1,28,29}
assert alpha_normal(A)==alpha_normal(B)
for f in intake['next_candidate']['field_interfaces'][:2]:
 arrow=f['input_well_needed'];assert A==at('intake',arrow['antecedent']['node'])and B==at('intake',arrow['consequent']['node'])
expected={'InputIntermediateWell542':A,'OutputRetainedCanonicalWell':B,'OriginalCanonicalWell5288':at('canonical',5288),'CommonGamma0':cg[0],'CommonGamma1':cg[1],'ParameterAlignedGamma0':pg[0],'ParameterAlignedGamma1':pg[1],'TargetGamma0_793':tg[0],'TargetGamma1_825':tg[1],'CanonicalCommonP0':common,'IntermediateP0':mp[-1],'CanonicalInputP8084':new_f[3],'IntermediateInputP':old_f[3],'IntermediateWholeU':old_u,'CanonicalC1U9325':new_u}
rootname='canonicalInputPGamma01IntermediateParameterWellToRetainedCanonical'
def source_check(q):
 assert q['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 for field,key in [('source_U_pin','whole_u'),('field_intake_pin','fields'),('canonical_X0_pin','canonical'),('source_intake_pin','intake'),('parent_certificate_sha256','parent')]:assert q[field]==PINS[key][1]
 assert len(q['templates'])==98 and q['templates'][:97]==par['templates']and q['terms'][:len(par['terms'])]==par['terms']
 qmap=load_dag(q);assert{k:qmap[v]for k,v in q['definitions'].items()}==expected
 r=q['templates'][-1];assert q['roots']==[rootname]==[r['name']]
 assert not r['parameters']and not r['guards']and qmap[r['output']]==imp(A,B)
 assert len(r['disequalities'])==96
 assert all(q['terms'][a][0]==q['terms'][b][0]=='NUM'and q['terms'][a][1]!=q['terms'][b][1]for a,b in r['disequalities'])
 return r
r=source_check(c);source_negatives=[]
for label,edit in[
 ('changed source pin',lambda q:q.__setitem__('source_U_pin','0'*64)),
 ('changed inherited template',lambda q:q['templates'][0].__setitem__('output',q['definitions']['InputIntermediateWell542'])),
 ('changed retained formula',lambda q:q['definitions'].__setitem__('OutputRetainedCanonicalWell',q['definitions']['InputIntermediateWell542'])),
 ('unconditional Well overclaim',lambda q:q['templates'][-1].__setitem__('output',q['definitions']['OutputRetainedCanonicalWell'])),
 ('open order premise',lambda q:q['templates'][-1].__setitem__('guards',[[0,1]]))]:
 bad=copy.deepcopy(c);edit(bad)
 try:source_check(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):source_negatives.append(label)
 else:raise AssertionError(('accepted source corruption',label))
# Import only the inspected native checker setup; its top-level tests/writes never run.
checker=PINS['checker'][0];setup=[]
for st in ast.parse(checker.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 setup.append(st)
ns={'__file__':str(checker)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(checker),'exec'),ns)
assert time.monotonic()-START<20
replay_start=time.monotonic();done,sizes,depths,counts=ns['ns']['replay'](c);replay_seconds=time.monotonic()-replay_start
assert len(done)==98 and not counts.get('CODE_ALIAS_R00',0)
# Account only for proof rows reachable from the selected endpoint.
seen=set();calls=Counter();primitives=Counter()
def reach(name,j):
 if(name,j)in seen:return
 seen.add((name,j));row=done[name]['proof'][j];kind=row['rule'];args=row['args']
 if kind=='CALL':
  target=args[0];calls[target]+=1;reach(target,done[target]['endpoint'])
 elif kind=='MP':
  for p in args:reach(name,p)
 elif kind=='GEN':reach(name,args[1])
 else:primitives[kind]+=1
reach(rootname,r['endpoint'])
assert not(set(primitives)-{'R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218'})
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_PARAMETER_WELL_SOURCE_AND_NATIVE_PASS','certificate_sha256':PINS['candidate'][1],'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'inputs':inputs,'exact_export':rootname,'antecedent':'literal intermediate Well542','consequent':'capture-safe S(S(canonical Well5288,33,28),34,29)','direction':'intermediate to retained canonical, contravariant input condition','source_path_reconstructed':True,'same_endpoint_in_gamma0_and_gamma1':True,'alpha_equivalent_complete_formulas':True,'free_labels':[1,28,29],'parameters':0,'order_guards':0,'true_literal_disequality_guards':96,'unchanged_parent_templates':97,'native_templates_replayed':len(done),'root_rows':len(r['proof']),'reachable_rows':len(seen),'reachable_calls':dict(calls),'reachable_primitives':dict(primitives),'source_negative_controls':source_negatives,'native_negative_controls_rerun':False,'native_replay_count':1,'native_replay_seconds':replay_seconds,'elapsed_seconds':time.monotonic()-START,'tree_nodes_integer_only':sizes[rootname],'tree_depth_integer_only':depths[rootname],'scope':'One finite native Well implication. No complete Gamma0/Gamma1, P0/P/U/X0 result; no kernel or literal-runtime proof.'}
out=Path(__file__).with_name('independent-review.json');assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:v for k,v in report.items()if k not in ['inputs','reachable_calls']},indent=2))
