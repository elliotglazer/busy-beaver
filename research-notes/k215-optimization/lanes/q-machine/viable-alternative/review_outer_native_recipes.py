"""Independent bounded replay of saved closed-hole outer recipes; no expansion."""
from pathlib import Path
from functools import lru_cache
import copy, hashlib, importlib.util, json
ROOT=Path(__file__).resolve().parents[3]
M=ROOT/'lanes/logical-basis/bb195-metatheory'; K=ROOT/'lanes/k-schema/viable-alternative'
spec=importlib.util.spec_from_file_location('accepted_size',M/'measure-native-template-size.py')
size=importlib.util.module_from_spec(spec);spec.loader.exec_module(size)
assert hashlib.sha256((M/'measure-native-template-size.py').read_bytes()).hexdigest()=='96380b3d93402f56dcc5a771ac9a44aba5942e2f4eaa24ff1536140f5879344b'
LIB={};CS={}
for branch,filename,pin in [('alpha','native-alpha-assembly-certificate.json','4b782d298be1a0f7c31545a155bb08e2341a0582b693fe04b959c20ed4d20c30'),('glue','native-recursive-glue-certificate.json','509e09105eb4d4c7a7b5e36ce1482efcdd1643f34056199ab52868addf199891')]:
 raw=(K/filename).read_bytes();assert hashlib.sha256(raw).hexdigest()==pin
 cert=json.loads(raw);CS[branch]=cert;stats=size.measure(cert)
 LIB[branch]={s['name']:(cert['terms'],s,m) for s,m in zip(cert['templates'],stats['templates'])}
assert CS['alpha']['templates'][:76]==CS['glue']['templates'][:76]
assert CS['alpha']['terms'][:4847]==CS['glue']['terms'][:4847]
assert set(LIB['alpha'])&set(LIB['glue'])=={s['name'] for s in CS['alpha']['templates'][:76]}

def tup(a):return tuple(tup(x) for x in a) if isinstance(a,list) else a
def I(a,b):return ('I',a,b)
def Q(x,a):return ('Q',x,a)
def R(a,b):return ('R',a,b)
def E(x,y):return ('E',x,y)
F=('NUM',1)
x,y,z,w,A,Ap,B,Bp,C,D=[('VAR',v) for v in ['x','y','z','w','A','Ap','B','Bp','C','D']]
H=E(y,x);L=Q(y,A);RR=Q(w,C);S=Q(w,D)
EXPECTED={
 'V_Bot':[I(F,Q(z,F))], 'V_Mem':[I(R(x,y),Q(z,R(x,y)))],
 'V_Imp':[I(I(A,B),Q(z,I(A,B)))],
 'V_Q_different':[I(Q(x,A),Q(z,Q(x,A)))],
 'V_Q_same':[I(Q(z,A),Q(z,Q(z,A)))],
 'T_identity':[I(H,I(A,A))]*2,
 'T_atom_First':[I(H,I(R(x,A),R(y,A))),I(H,I(R(y,A),R(x,A)))],
 'T_atom_Second':[I(H,I(R(A,x),R(A,y))),I(H,I(R(A,y),R(A,x)))],
 'T_atom_Diagonal':[I(H,I(R(x,x),R(y,y))),I(H,I(R(y,y),R(x,x)))],
 'T_Imp':[I(H,I(I(A,B),I(Ap,Bp))),I(H,I(I(Ap,Bp),I(A,B)))],
 'T_Q_safe':[I(H,I(Q(z,A),Q(z,C))),I(H,I(Q(z,C),Q(z,A)))],
 'T_Q_capture':[I(H,I(L,S)),I(H,I(S,L))],
 'Alpha_identity':[I(Q(x,A),Q(x,A))]*2,
 'Alpha_general':[I(Q(x,A),Q(y,C)),I(Q(y,C),Q(x,A))]}

def plus(*cs):
 r={}
 for c in cs:
  for k,v in c.items():r[k]=r.get(k,0)+v
 return r

def merge(*cs):
 r={}
 for c in cs:
  for k,v in c.items():r[k]=max(r.get(k,-1),v)
 return r

@lru_cache(None)
def profile(t):
 if t[0]=='VAR':assert len(t)==2;return {t[1]:0}
 if t[0]=='NUM':assert len(t)==2 and type(t[1]) is int and t[1]>=0;return {'#literal':0}
 assert t[0] in ('I','Q','R','E') and len(t)==3
 return {k:v+1 for k,v in merge(profile(t[1]),profile(t[2])).items()}

def instantiate(ts,index,env):
 if index in env:return env[index]
 t=ts[index]
 if t[0]=='NUM':return ('NUM',t[1])
 assert t[0] in ('I','Q','R','E')
 return (t[0],instantiate(ts,t[1],env),instantiate(ts,t[2],env))

def check(report):
 assert [r['name'] for r in report['recipes']]==list(EXPECTED)
 summary={}
 for recipe in report['recipes']:
  name=recipe['name'];guards={frozenset(tup(t) for t in g) for g in recipe['guard_pairs']}
  assert all(len(g)==2 for g in guards)
  vals=[];costs=[];seen_holes=set();allprof={}
  for i,row in enumerate(recipe['rows']):
   rule=row['rule'];args=row['args'];out=tup(row['output']);extra={}
   if rule=='CLOSED_HOLE':
    assert len(args)==1;h=args[0];assert h not in seen_holes;seen_holes.add(h)
    assert out==tup(recipe['closed_holes'][h]);cost={h:1}
   elif rule=='CALL':
    branch,callee,actuals=args;actuals=[tup(t) for t in actuals]
    ts,s,m=LIB[branch][callee];assert len(actuals)==len(s['parameters']) and s['guards']==[]
    env=dict(zip(s['parameters'],actuals))
    assert out==instantiate(ts,s['output'],env)
    for a,b in s.get('disequalities',[]):
     pair=frozenset([instantiate(ts,a,env),instantiate(ts,b,env)])
     assert len(pair)==2 and pair in guards
    cost={'#':m['endpoint_tree_nodes']}
    for param,actual in zip(m['parameter_depths'],actuals):
     if param['depth'] is not None:extra=merge(extra,{k:v+param['depth'] for k,v in profile(actual).items()})
     extra=merge(extra,profile(actual))
    if m['literal_constructor_depth'] is not None:extra=merge(extra,{'#literal':m['literal_constructor_depth']})
   elif rule=='MP':
    assert len(args)==2 and all(type(j) is int and 0<=j<i for j in args)
    a,b=args;assert vals[a][0]=='I' and vals[a][1]==vals[b] and out==vals[a][2]
    cost=plus({'#':1},costs[a],costs[b])
   elif rule=='GEN':
    label,j=args;assert type(j) is int and 0<=j<i
    assert out==Q(tup(label),vals[j]);cost=plus({'#':1},costs[j])
   elif rule=='SYM':
    a,b=[tup(t) for t in args];assert out==I(E(a,b),E(b,a));cost={'#':1}
   else:raise AssertionError(rule)
   assert cost==row['cost'];vals.append(out);costs.append(cost)
   allprof=merge(allprof,profile(out),extra)
  assert seen_holes==set(recipe['closed_holes'])
  roots=recipe['roots'];assert all(type(i) is int and 0<=i<len(vals) for i in roots)
  assert [vals[i] for i in roots]==EXPECTED[name]==[tup(t) for t in recipe['root_outputs']]
  assert plus(*(costs[i] for i in roots))==recipe['tree_cost']
  assert allprof==recipe['new_numeric_depth_profile'] and max(allprof.values())==recipe['new_numeric_depth']
  summary[name]=(recipe['tree_cost'],recipe['new_numeric_depth'])
 c0=max(v[0].get('#',0) for k,v in summary.items() if not k.startswith('Alpha'))
 ca=max(v[0].get('#',0) for k,v in summary.items() if k.startswith('Alpha'))
 assert (c0,ca,c0+ca,max(v[1] for v in summary.values()))==(report['C0_V_T'],report['CA_Alpha'],report['Csum'],report['all_new_numeral_depth'])
 return summary

if __name__=='__main__':
 raw=(M/'outer-native-recipes-measurement.json').read_bytes()
 assert hashlib.sha256(raw).hexdigest()=='b678a1d8bf5d020cb5424b77745d4d113dc2a63168b069423729bcee4b58cdb1'
 data=json.loads(raw);result=check(data);negative=[]
 for mode in ['hole_cost','gen_label','mp_direction','call_argument','root_direction']:
  bad=copy.deepcopy(data)
  if mode=='hole_cost':next(r for r in bad['recipes'][2]['rows'] if r['rule']=='CLOSED_HOLE')['cost']={}
  elif mode=='gen_label':next(r for r in bad['recipes'][2]['rows'] if r['rule']=='GEN')['args'][0]=['NUM',0]
  elif mode=='mp_direction':next(r for r in bad['recipes'][2]['rows'] if r['rule']=='MP')['args'].reverse()
  elif mode=='call_argument':next(r for r in bad['recipes'][1]['rows'] if r['rule']=='CALL')['args'][2][0]=['NUM',0]
  else:bad['recipes'][-1]['roots'].reverse()
  try:check(bad)
  except (AssertionError,KeyError,IndexError,TypeError):negative.append(mode)
  else:raise AssertionError(('mutation accepted',mode))
 print(json.dumps({'status':'OUTER_RECIPE_INDEPENDENT_REPLAY_PASS','recipes':len(result),'C0':data['C0_V_T'],'CA':data['CA_Alpha'],'depth':data['all_new_numeral_depth'],'negative_controls':negative,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},indent=2))
