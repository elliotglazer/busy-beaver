"""Bounded replay and exact expanded endpoint tests; no numeric expansion."""
from pathlib import Path
from datetime import datetime, timezone
from functools import lru_cache
import ast, copy, hashlib, json
H=Path(__file__).resolve().parent; M=H.parents[2]/'lanes/logical-basis/bb195-metatheory'
cp=H/'native-empty-relation-equality-certificate.json'
assert hashlib.sha256(cp.read_bytes()).hexdigest()=='3a96d02917ebb590d17df2fb56e29a675efd4f0b967415db85ffcc7f1ba23142'
C=json.loads(cp.read_text());B=json.loads((M/'native-empty-supported-row-certificate.json').read_text())
assert C['templates'][:-1]==B['templates'] and C['terms'][:len(B['terms'])]==B['terms']
reader=H/'review_native_r00_erasure.py';body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env)
replay=env['ns']['replay']
D,S,DP,CT=replay(C)
ix={tuple(t):i for i,t in enumerate(C['terms'])}
def T(k,*a):return ix[(k,*a)]
def I(a,b):return T('I',a,b)
def N(a):return I(a,T('NUM',1))
def Q(x,a):return T('Q',x,a)
def R(a,b):return T('R',a,b)
def AND(a,b):return N(I(a,N(b)))
def EX(x,a):return N(Q(x,N(a)))
def iff(a,b):return AND(I(a,b),I(b,a))
num=lambda n:T('NUM',n)
d,w,r,s,p,u,v,ps,pt,k,q=[num(n) for n in (1,2,3,11,5,6,7,8,9,10,100)]
def Dom(x):return Q(w,I(R(d,w),R(x,w)))
def allD(x,a):return Q(x,I(Dom(x),a))
def exD(x,a):return EX(x,AND(Dom(x),a))
def Nb(a,b):return AND(Q(q,iff(R(a,q),R(b,q))),Q(q,iff(R(q,a),R(q,b))))
def Sing(x,a):return allD(k,iff(R(a,k),Nb(k,x)))
def Dbl(x,y,a):return allD(k,iff(R(a,k),I(N(Nb(k,x)),Nb(k,y))))
Pair=exD(ps,exD(pt,AND(Sing(u,ps),AND(Dbl(u,v,pt),Dbl(ps,pt,p)))))
def App(a):return exD(p,AND(R(a,p),Pair))
A=App(r); BB=App(s); NA=allD(u,allD(v,N(A)));NB=allD(u,allD(v,N(BB)))
EQ=allD(u,allD(v,iff(A,BB)));out=I(NA,I(NB,EQ))
schema=C['templates'][-1]
assert schema['output']==out and schema['parameters']==schema['guards']==schema['disequalities']==[]
assert C['roots']==[schema['name']]
assert C['definitions']['Pair_uvp']==Pair and C['definitions']['App_ruv']==A and C['definitions']['App_suv']==BB
assert C['definitions']['NoApp']==NA and C['definitions']['NoApp_s']==NB and C['definitions']['EqRel_rs']==EQ
@lru_cache(None)
def fv(i):
 z=C['terms'][i]
 if z[0]=='NUM':return frozenset()
 if z[0]=='R':
  assert all(C['terms'][a][0]=='NUM' for a in z[1:])
  return frozenset(C['terms'][a][1] for a in z[1:])
 if z[0]=='I':return fv(z[1])|fv(z[2])
 if z[0]=='Q':
  assert C['terms'][z[1]][0]=='NUM'
  return fv(z[2])-{C['terms'][z[1]][1]}
 raise AssertionError(('unexpected endpoint syntax',z))
assert fv(out)=={1,3,11}
assert set(r0['rule'] for r0 in schema['proof']) <= {'CALL','H1','H6','MP','GEN'}
assert len([r0 for r0 in schema['proof'] if r0['rule']=='GEN'])==2
negative=[]
for mode in ('remove_first_premise','remove_second_premise','replace_equalized_row','swap_equivalence_operands','change_outer_GEN','change_inner_GEN','open_hypothesis','circular_MP'):
 bad=copy.deepcopy(C);ss=bad['templates'][-1];pool={tuple(z):i for i,z in enumerate(bad['terms'])}
 def add(k,*a):
  z=(k,*a)
  if z not in pool:pool[z]=len(bad['terms']);bad['terms'].append(list(z))
  return pool[z]
 def repl(i,old,new):
  if i==old:return new
  z=bad['terms'][i]
  return add(z[0],repl(z[1],old,new),repl(z[2],old,new)) if z[0] in ('I','Q','R','E') else i
 if mode=='remove_first_premise':ss['output']=add('I',NB,EQ)
 elif mode=='remove_second_premise':ss['output']=add('I',NA,EQ)
 elif mode=='replace_equalized_row':ss['output']=add('I',NA,add('I',NB,repl(EQ,s,r)))
 elif mode=='swap_equivalence_operands':
  fwd=I(A,BB);rev=I(BB,A)
  wrong=add('I',add('I',rev,add('I',fwd,num(1))),num(1))
  qv=add('Q',v,add('I',Dom(v),wrong));qu=add('Q',u,add('I',Dom(u),qv))
  ss['output']=add('I',NA,add('I',NB,qu))
 elif mode.startswith('change_'):
  target=u if mode=='change_outer_GEN' else v
  rr=next(r0 for r0 in ss['proof'] if r0['rule']=='GEN' and r0['args'][0]==target);rr['args'][0]=p
 elif mode=='open_hypothesis':ss['proof'][0]['rule']='HYP'
 else:
  j=next(j for j,r0 in enumerate(ss['proof']) if r0['rule']=='MP');ss['proof'][j]['args'][0]=j
 # Every changed endpoint has a real, topologically valid term pool.
 for j,z in enumerate(bad['terms']):
  if z[0] in ('I','Q','R','E'):assert 0<=z[1]<j and 0<=z[2]<j
 try:replay(bad)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(('accepted mutant',mode))
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'EXACT_ENDPOINT_AND_NATIVE_REPLAY_PASS',
 'certificate_sha256':hashlib.sha256(cp.read_bytes()).hexdigest(),
 'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'templates':len(D),'new_root_rows':len(schema['proof']),'new_root_tree_nodes':S[schema['name']],
 'parent_maximum_tree_nodes':max(S[x['name']] for x in B['templates']),
 'new_library_maximum_tree_nodes':max(S.values()),'new_root_free_labels':sorted(fv(out)),
 'negative_controls_with_valid_term_pools':negative,
 'scope':'Self-check of this author lane artifact, not an independent reviewer or kernel theorem. Old resource constants are not asserted for future merged libraries.'}
pout=H/'native-empty-relation-equality-endpoint-check.json';assert not pout.exists();pout.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
