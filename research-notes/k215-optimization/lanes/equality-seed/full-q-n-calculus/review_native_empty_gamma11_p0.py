"""Independent source/endpoint/binder replay for the exact Gamma11 P0 witness."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,copy,hashlib,json
H=Path(__file__).resolve().parent;ROOT=H.parents[2];M=ROOT/'lanes/logical-basis/bb195-metatheory'
pins={
'native-empty-gamma11-p0-certificate.json':'d1ff17aa1193b15c8664d3b30e64927d89285a3a1c9a26ea2133947641ffa008',
'native-empty-gamma11-p0-proof.txt':'43cf1ab54f7352a3334eb019cfab4efccd9e5f48075c7cb78d63176d9a62b073',
'build-native-empty-gamma11-p0.py':'e1b65b153c7d54515e477bcfb0bc97c6d044c87aca0185c7e5a719e85d5e0855',
'native-empty-supported-filter-certificate.json':'52cdd41dd8fd8322e5424f6b2484f3996aef5ba18b08b857c3d3ffac555797b9',
'native-empty-supported-row-certificate.json':'abbc0db5586b933b23d1b152f59800dec8d35baa8a1c7ba9749fcd3c16c0af1b'}
for f,h in pins.items():assert hashlib.sha256((M/f).read_bytes()).hexdigest()==h
src=ROOT/'lanes/equality-seed/full-q/concrete-interpretation/finite-comprehension-list.txt'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='3782eb6fa0d7e0ec0e5dd0228e0bba1a9cb1cc980dd52c7c78ba743f4161f528'
C=json.loads((M/'native-empty-gamma11-p0-certificate.json').read_text());B=json.loads((M/'native-empty-supported-filter-certificate.json').read_text());P=json.loads((M/'native-empty-supported-row-certificate.json').read_text())
assert C['parent_certificate_sha256']==pins['native-empty-supported-filter-certificate.json']
assert C['terms'][:len(B['terms'])]==B['terms'] and B['terms'][:len(P['terms'])]==P['terms']
assert B['templates'][:len(P['templates'])]==P['templates']
old={s['name']:s for s in B['templates']}
for s in C['templates']:
 if s['name'] in old:assert s==old[s['name']]
ix={tuple(t):i for i,t in enumerate(C['terms'])}
def T(k,*a):return ix[(k,*a)]
def I(a,b):return T('I',a,b)
def Q(x,a):return T('Q',x,a)
def R(a,b):return T('R',a,b)
num=lambda n:T('NUM',n)
F=num(1)
def N(a):return I(a,F)
def AND(a,b):return N(I(a,N(b)))
def EX(x,a):return N(Q(x,N(a)))
def IFF(a,b):return AND(I(a,b),I(b,a))
def Dom(x):return Q(num(2),I(R(num(1),num(2)),R(x,num(2))))
def allD(x,a):return Q(x,I(Dom(x),a))
def exD(x,a):return EX(x,AND(Dom(x),a))
def Nb(a,b):
 q=num(100)
 return AND(Q(q,IFF(R(a,q),R(b,q))),Q(q,IFF(R(q,a),R(q,b))))
def Sing(a,z):
 k=num(10);return allD(k,IFF(R(z,k),Nb(k,a)))
def Dbl(a,b,z):
 k=num(10);return allD(k,IFF(R(z,k),I(N(Nb(k,a)),Nb(k,b))))
def Pair(a,b,p):
 s,t=num(8),num(9)
 return exD(s,exD(t,AND(Sing(a,s),AND(Dbl(a,b,t),Dbl(s,t,p)))))
def App(row,a,b):
 p=num(5);return exD(p,AND(R(row,p),Pair(a,b,p)))
def Well(row,support):
 p,u,v=map(num,(5,6,7))
 return allD(p,allD(u,allD(v,I(AND(R(row,p),Pair(u,v,p)),AND(R(support,u),R(support,v))))))
u,v=map(num,(6,7));row=num(3);bound=num(11);support=num(14)
NoApp=allD(u,allD(v,N(App(bound,u,v))))
assert NoApp==C['definitions']['BoundNoApp']
rr,rs,sr,ss,fr,fs,gr,gs,ou,ov,z=map(num,(20,21,22,23,24,25,26,27,28,29,30))
Ar=App(rr,u,v);As=App(sr,u,v)
gammas=[Ar,N(Ar),I(N(Ar),As),AND(Ar,As),Nb(u,v),N(AND(Nb(u,ou),Nb(v,ov))),App(rr,u,u),App(rr,v,v),AND(Nb(u,v),exD(z,AND(App(rr,z,z),App(sr,z,v)))),AND(Nb(u,v),exD(z,AND(App(rr,z,z),App(sr,u,z)))),AND(Nb(u,v),exD(z,AND(App(fr,u,z),App(gr,u,z))))]
assert gammas==C['definitions']['Gamma11']
params=[[('rel',rr,rs)],[('rel',rr,rs)],[('rel',rr,rs),('rel',sr,ss)],[('rel',rr,rs),('rel',sr,ss)],[],[('obj',ou),('obj',ov)],[('rel',rr,rs)],[('rel',rr,rs)],[('rel',rr,rs),('rel',sr,ss)],[('rel',rr,rs),('rel',sr,ss)],[('rel',fr,fs),('rel',gr,gs)]]
assert json.loads(json.dumps(params))==C['gamma_parameters']
lookup={s['name']:s for s in C['templates']};clauses=[]
roots=[]
for i,g in enumerate(gammas):
 matrix=allD(u,allD(v,IFF(App(row,u,v),AND(App(bound,u,v),g))))
 witness=exD(row,exD(support,AND(Well(row,support),matrix)))
 inst=lookup['emptyGamma%02dFilterExistsFixed'%i]
 assert inst['output']==I(NoApp,witness) and inst['parameters']==[] and inst['guards']==[]
 assert len(inst['proof'])==1 and inst['proof'][0]['rule']=='CALL'
 assert inst['proof'][0]['args'][0]=='emptySupportedArbitraryFilterExistsFixed' and inst['proof'][0]['args'][1]==[g]
 formula=witness
 for pp in reversed(params[i]):
  if pp[0]=='obj':formula=allD(pp[1],formula)
  else:formula=allD(pp[1],allD(pp[2],I(Well(pp[1],pp[2]),formula)))
 closure=lookup['emptyGamma%02dClosureFixed'%i]
 assert closure['output']==I(NoApp,formula) and closure['parameters']==[] and closure['guards']==[]
 clauses.append(formula)
 roots.append(inst['name'])
P0=clauses[-1]
for c in reversed(clauses[:-1]):P0=AND(c,P0)
assert clauses==C['definitions']['GammaClauses'] and P0==C['definitions']['P0_bound11']
final=lookup['emptyInitialRelationHasP0Fixed']
assert final['output']==I(NoApp,P0) and final['parameters']==final['guards']==[]
assert C['roots']==roots+['emptyGamma%02dClosureFixed'%i for i in range(11)]+[final['name']]
@lru_cache(None)
def fv(i):
 t=C['terms'][i]
 if t[0]=='NUM':return frozenset()
 if t[0]=='R':
  assert all(C['terms'][j][0]=='NUM' for j in t[1:]);return frozenset(C['terms'][j][1] for j in t[1:])
 if t[0]=='I':return fv(t[1])|fv(t[2])
 if t[0]=='Q':
  assert C['terms'][t[1]][0]=='NUM';return fv(t[2])-{C['terms'][t[1]][1]}
 raise AssertionError(t)
assert fv(final['output'])=={1,11}
for g in gammas:assert not(fv(g)&{3,14,5,8,9,10,100})
# All parameterized and concrete guard checks are also replayed below.
for s in [lookup[n] for n in C['roots']]:
 for a,b in s['disequalities']:assert C['terms'][a][0]==C['terms'][b][0]=='NUM' and C['terms'][a][1]!=C['terms'][b][1]
reader=H/'review_native_r00_erasure.py';body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env)
replay=env['ns']['replay'];done,sizes,depths,counts=replay(C)
# Exact dependency-closed pruning, with no renamed/reordered retained parent proof.
needed=set()
def visit(n):
 if n in needed:return
 needed.add(n)
 for r in lookup[n]['proof']:
  if r['rule']=='CALL':visit(r['args'][0])
for n in C['roots']:visit(n)
assert needed==set(lookup)
unpruned_names=[s['name'] for s in B['templates']]+['emptyGamma%02dFilterExistsFixed'%i for i in range(11)]+['boundEmptyParameterVacuity']+['emptyGamma%02dClosureFixed'%i for i in range(11)]+['emptyInitialRelationHasP0Fixed']
assert len(unpruned_names)==140
assert [unpruned_names[i] for i in C['retained_template_indices']]==[s['name'] for s in C['templates']]
negative=[]
for mode in ('gamma0_wrong_relation','gamma5_missing_negation','gamma8_wrong_orientation','gamma9_wrong_orientation','gamma10_wrong_graph','remove_well','wrong_parameter_order','missing_final_guard','drop_empty','wrong_support_witness','missing_dependency'):
 bad=copy.deepcopy(C);look={s['name']:s for s in bad['templates']};pool={tuple(t):i for i,t in enumerate(bad['terms'])}
 def add(k,*a):
  t=(k,*a)
  if t not in pool:pool[t]=len(bad['terms']);bad['terms'].append(list(t))
  return pool[t]
 if mode.startswith('gamma'):
  idx={'gamma0_wrong_relation':0,'gamma5_missing_negation':5,'gamma8_wrong_orientation':8,'gamma9_wrong_orientation':9,'gamma10_wrong_graph':10}[mode]
  wrong=gammas[1] if idx==0 else C['terms'][gammas[5]][1] if idx==5 else gammas[9] if idx==8 else gammas[8]
  rr0=look['emptyGamma%02dFilterExistsFixed'%idx]['proof'][0];rr0['args']=[rr0['args'][0],[wrong],rr0['args'][2]]
 elif mode=='remove_well':
  base_witness=C['terms'][lookup['emptyGamma00FilterExistsFixed']['output']][2]
  inner=add('Q',rs,add('I',Dom(rs),base_witness));closed=add('Q',rr,add('I',Dom(rr),inner))
  look['emptyGamma00ClosureFixed']['output']=add('I',NoApp,closed)
 elif mode=='wrong_parameter_order':
  witness=C['terms'][lookup['emptyGamma05FilterExistsFixed']['output']][2]
  inn=add('Q',ou,add('I',Dom(ou),witness));outer=add('Q',ov,add('I',Dom(ov),inn))
  look['emptyGamma05ClosureFixed']['output']=add('I',NoApp,outer)
 elif mode=='missing_final_guard':look[final['name']]['disequalities']=look[final['name']]['disequalities'][1:]
 elif mode=='drop_empty':look[final['name']]['output']=P0
 elif mode=='wrong_support_witness':
  s0=look['emptySupportedArbitraryFilterExistsFixed'];a0=next(r0 for r0 in s0['proof'] if r0['rule']=='CALL' and r0['args'][0]=='asDomainNonempty')
  args=list(a0['args'][1]);args[1]=num(4);a0['args']=[a0['args'][0],args,a0['args'][2]]
 else:bad['templates']=[s0 for s0 in bad['templates'] if s0['name']!='boundEmptyParameterVacuity']
 for i,t in enumerate(bad['terms']):
  if t[0] in ('I','Q','R','E'):assert 0<=t[1]<i and 0<=t[2]<i
 try:replay(bad)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_EXACT_GAMMA11_P0_REPLAY_PASS','pins':pins,
 'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'templates':len(done),'pruning_exact':True,'gamma_count':len(gammas),'final_free_labels':sorted(fv(final['output'])),
 'final_guard_count':len(final['disequalities']),'final_tree_nodes':sizes[final['name']],'final_tree_depth':depths[final['name']],
 'negative_controls':negative,'scope':'Fully expanded eleven initial-supported-relation filter clauses and actual witnesses, yielding NoApp11 -> P0(row11). Not sub(P0), U, cardinal-D, J, EqD, or kernel verification.'}
out=H/'native-empty-gamma11-p0-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
