"""Independent generic Nb100/Nb4096 native proof review, including x=y."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative'
P=K/'native-neighborhood-probe-change-certificate.json';PIN='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';assert hashlib.sha256(P.read_bytes()).hexdigest()==PIN;C=json.loads(P.read_text())
bp=H/'native-r-only-library-q218.json';BP='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36';assert hashlib.sha256(bp.read_bytes()).hexdigest()==BP;Base=json.loads(bp.read_text())
assert C['templates'][:95]==Base['templates'] and C['terms'][:len(Base['terms'])]==Base['terms'] and C['source_pin']==Base['source_pin'] and C['parent_certificate_sha256']==BP
# Independent canonical DAG, with exact unrelativized Q probe quantifiers.
ct=[];pool={}
def mk(*a):
 if a not in pool:pool[a]=len(ct);ct.append(a)
 return pool[a]
def canon(ts):
 z=[]
 for t in ts:z.append(mk(t[0],z[t[1]],z[t[2]]) if t[0] in ('I','Q','R','E') else mk(*t))
 return z
cm=canon(C['terms']);Num=lambda n:mk('NUM',n);F=Num(1);x=mk('VAR','probeChange','x');y=mk('VAR','probeChange','y')
I=lambda a,b:mk('I',a,b);Q=lambda a,b:mk('Q',a,b);R=lambda a,b:mk('R',a,b)
N=lambda a:I(a,F);And=lambda a,b:N(I(a,N(b)));Iff=lambda a,b:And(I(a,b),I(b,a))
def nb(p):return And(Q(Num(p),Iff(R(x,Num(p)),R(y,Num(p)))),Q(Num(p),Iff(R(Num(p),x),R(Num(p),y))))
expect=[I(nb(100),nb(4096)),I(nb(4096),nb(100))];roots=C['templates'][-2:]
guards={frozenset((a,b)) for a,b in [(x,Num(100)),(x,Num(4096)),(y,Num(100)),(y,Num(4096)),(Num(100),Num(4096))]}
for s,target in zip(roots,expect):
 assert [cm[a] for a in s['parameters']]==[x,y] and cm[s['output']]==target and s['guards']==[]
 assert len(s['disequalities'])==5 and {frozenset((cm[a],cm[b])) for a,b in s['disequalities']}==guards
 assert all(rr['rule'] not in ('CODE_ALIAS_R00','HYP','SUBST','GATE') for rr in s['proof'])
# Confirm neither proof quantifies a schematic endpoint: only the two probes.
for s in roots:
 for rr in s['proof']:
  if rr['rule']=='GEN':assert C['terms'][rr['args'][0]] in (['NUM',100],['NUM',4096])
reader=H/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
body=[]
for n in ast.parse(reader.read_text()).body:
 if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Tuple):break
 body.append(n)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
done,sizes,depths,counts=replay(C);assert len(done)==97
# Append exact one-CALL wrappers. Replaying x=y exposes any hidden endpoint
# disequality in called schemas without expanding or regenerating the proofs.
def diagonal_case(label):
 d=copy.deepcopy(C);ts=d['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
 def term(*a):
  if a not in ix:ix[a]=len(ts);ts.append(list(a))
  return ix[a]
 z=term('NUM',label) if type(label)is int else term('VAR','diagonalDiagnostic',label)
 a,b=roots[0]['parameters'];mapping={a:z,b:z}
 @lru_cache(None)
 def inst(j):
  if j in mapping:return mapping[j]
  t=ts[j];return term(t[0],inst(t[1]),inst(t[2])) if t[0] in ('I','Q','R','E') else j
 for index,s in enumerate(roots):
  out=inst(s['output']);ne=[]
  for p,q in s['disequalities']:
   pair=[inst(p),inst(q)]
   if pair not in ne and pair[::-1] not in ne:ne.append(pair)
  d['templates'].append({'name':'diagonalDiagnostic'+str(index),'parameters':[] if type(label)is int else [z],'guards':[],'disequalities':ne,'output':out,'proof':[{'formula':out,'rule':'CALL','args':[s['name'],[z,z],[]]}],'endpoint':0})
 return d
cases=[]
for label in ('z',0,1,7,101,4097):
 d=diagonal_case(label);assert len(replay(d)[0])==99;cases.append(label)
negative=[]
for k in (-2,-1):
 for j in range(5):
  d=copy.deepcopy(C);del d['templates'][k]['disequalities'][j]
  try:replay(d)
  except (AssertionError,KeyError,IndexError,ValueError):negative.append('guard_%s_%s'%(k,j))
  else:raise AssertionError(('removed guard accepted',k,j))
for label in (100,4096):
 try:replay(diagonal_case(label))
 except (AssertionError,KeyError,IndexError,ValueError):negative.append('capture_endpoint_'+str(label))
 else:raise AssertionError(('capturing endpoint accepted',label))
for mode in ('wrong_direction','wrong_GEN','wrong_SYM','open_HYP','forward_MP','self_CALL'):
 d=copy.deepcopy(C);s=d['templates'][-2]
 if mode=='wrong_direction':s['output']=d['templates'][-1]['output']
 elif mode=='wrong_GEN':
  rr=next(rr for rr in s['proof'] if rr['rule']=='GEN');rr['args'][0]=s['parameters'][0]
 elif mode=='wrong_SYM':next(rr for rr in d['templates'][-1]['proof'] if rr['rule']=='SYM')['args'].reverse()
 elif mode=='open_HYP':s['proof'][0]['rule']='HYP'
 elif mode=='self_CALL':next(rr for rr in s['proof'] if rr['rule']=='CALL')['args'][0]=s['name']
 else:
  j=next(j for j,rr in enumerate(s['proof']) if rr['rule']=='MP');s['proof'][j]['args'][0]=j
 try:replay(d)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_NATIVE_PROBE_CHANGE_PASS','certificate_sha256':PIN,'base_sha256':BP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'templates':len(done),'literal_parent_templates':95,'roots':{s['name']:{'rows':len(s['proof']),'tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']],'rules':dict(Counter(rr['rule'] for rr in s['proof']))} for s in roots},'diagonal_cases_passed':cases,'negative_controls':negative,'scope':'Exactly Nb100(x,y) iff Nb4096(x,y), x/y distinct from both probes, x=y allowed. No whole Pair/App/X0 alpha adapter or kernel theorem.'}
out=H/'native-neighborhood-probe-change-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
