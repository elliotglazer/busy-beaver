"""Independent exact-interface and finite native replay for the P-typed union witness."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,copy,hashlib,json
H=Path(__file__).resolve().parent;R=H.parents[2];E=R/'lanes/equality-seed/full-q-n-calculus'
cp=E/'native-empty-union-p-witness-certificate.json';CP='0f6f000fb40060638627d75e5e5f35b8c838ce16a6e99d61cfa5428041639828'
pp=H/'native-empty-p-domain-certificate.json';PP='845078a073f85ff0dcaf6224f772a397d081b8fb91cbdcca8911d131ae2c0042'
bp=H/'native-r-only-library-q218.json';BP='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'
for p,h in ((cp,CP),(pp,PP),(bp,BP)):assert hashlib.sha256(p.read_bytes()).hexdigest()==h
C=json.loads(cp.read_text());Psrc=json.loads(pp.read_text());Base=json.loads(bp.read_text());name='emptyUnionHasPTypedWitnessFixed'
# Shared canonical DAG identities, never expanded trees or numeric evaluations.
ct=[];pool={}
def mk(*t):
 if t not in pool:pool[t]=len(ct);ct.append(t)
 return pool[t]
def canon(ts):
 out=[]
 for t in ts:out.append(mk(t[0],out[t[1]],out[t[2]]) if t[0] in ('I','Q','R','E') else mk(*t))
 return out
cm,pm,bm=canon(C['terms']),canon(Psrc['terms']),canon(Base['terms'])
N=lambda n:mk('NUM',n)
F=N(1)
def i(a,b):return mk('I',a,b)
def q(x,a):return mk('Q',N(x),a)
def r(x,y):return mk('R',N(x),N(y))
def neg(a):return i(a,F)
def ex(x,a):return neg(q(x,neg(a)))
def And(a,b):return neg(i(a,neg(b)))
def Iff(a,b):return And(i(a,b),i(b,a))
def D(x):return q(2,i(r(1,2),r(x,2)))
def All(x,a):return q(x,i(D(x),a))
@lru_cache(None)
def free(a):
 t=ct[a]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':return frozenset(ct[z][1] for z in t[1:])
 if t[0]=='I':return free(t[1])|free(t[2])
 assert t[0]=='Q';return free(t[2])-{ct[t[1]][1]}
@lru_cache(None)
def sub(a,pairs):
 m=dict(pairs);t=ct[a]
 if t[0]=='NUM':return a
 if t[0]=='R':return r(*(m.get(ct[z][1],ct[z][1]) for z in t[1:]))
 if t[0]=='I':return i(sub(t[1],pairs),sub(t[2],pairs))
 assert t[0]=='Q';z=ct[t[1]][1];m.pop(z,None)
 assert all(y!=z for x,y in m.items() if x in free(t[2])),('capture',z,m)
 return q(z,sub(t[2],tuple(sorted(m.items()))))
def source_def(n):return pm[Psrc['definitions'][n]]
def app(row,x,y):return sub(source_def('App_ruv'),((3,row),(6,x),(7,y)))
def well(row,support):return sub(source_def('Well_rc'),((3,row),(4,support)))
p0=source_def('P0_bound11');assert free(p0)=={1,11}
def PPfun(row):return All(11,All(12,i(well(11,12),i(All(6,All(7,i(app(11,6,7),app(row,6,7)))),p0))))
assert PPfun(3)==source_def('P_row3') and free(PPfun(3))=={1,3}
assert sub(PPfun(3),((3,40),))==PPfun(40)
assert sub(PPfun(42),((42,40),))==PPfun(40)
# Crucial shadowing negative: global NUM3 rewriting changes the inner witness binder.
def raw_num_sub(a,x,y):
 t=ct[a]
 if t[0]=='NUM':return N(y) if t[1]==x else a
 if t[0]=='VAR':return a
 return mk(t[0],raw_num_sub(t[1],x,y),raw_num_sub(t[2],x,y))
# Memoize to avoid repeating the large shared P0 body.
raw_num_sub=lru_cache(None)(raw_num_sub)
assert raw_num_sub(PPfun(3),3,40)!=PPfun(40)
def union(row):return All(6,All(7,Iff(app(row,6,7),i(neg(app(3,6,7)),app(40,6,7)))))
NA=All(6,All(7,neg(app(3,6,7))))
Typed=And(D(40),And(D(41),And(well(40,41),PPfun(40))))
Body=And(D(42),ex(43,And(D(43),And(well(42,43),And(PPfun(42),union(42))))))
Expected=i(NA,i(Typed,ex(42,Body)))
expected_defs={'P0_bound11':p0,'P_source40':PPfun(40),'P_witness42':PPfun(42),'NoApp_empty3':NA,'TypedSource':Typed,'Union_self':union(40),'Union_witness':union(42),'WitnessBody':Body}
for key,val in expected_defs.items():assert cm[C['definitions'][key]]==val,key
root=next(s for s in C['templates'] if s['name']==name)
assert cm[root['output']]==Expected and not root['parameters'] and not root['guards'] and free(Expected)=={1,3,40,41}
assert C['source_pin']==Base['source_pin'] and C['parent_certificate_sha256']==BP and C['p_definition_source_sha256']==PP
# Every inherited schema and proof row is identical after canonical term mapping.
def normalize_schema(s,m):
 out=copy.deepcopy(s)
 out['parameters']=[m[a] for a in s['parameters']];out['output']=m[s['output']]
 for k in ('guards','disequalities'):out[k]=[[m[a],m[b]] for a,b in s.get(k,[])]
 for rr in out['proof']:
  rr['formula']=m[rr['formula']];a=rr['args'];k=rr['rule']
  if k=='CALL':rr['args']=[a[0],[m[x] for x in a[1]],a[2]]
  elif k in ('MP','CODE_ALIAS_R00'):pass
  elif k=='GEN':rr['args']=[m[a[0]],a[1]]
  elif k=='R8':rr['args']=[*[m[x] for x in a[:4]],a[4]]
  else:rr['args']=[m[x] for x in a]
 return out
parents={s['name']:(s,bm) for s in Base['templates']}
ss=next(s for s in Psrc['templates'] if s['name']=='conditionalExistentialMapWithVacuity');parents[ss['name']]=(ss,pm)
for s in C['templates']:
 if s['name']==name:continue
 old,m=parents[s['name']];assert normalize_schema(s,cm)==normalize_schema(old,m),s['name']
# Replay uses the already independent native row reader, with pinned Q218 gate.
reader=H/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
done,sizes,depths,counts=replay(C);assert len(done)==75 and not counts.get('CODE_ALIAS_R00',0)
assert all(C['terms'][a][0]==C['terms'][b][0]=='NUM' and C['terms'][a][1]!=C['terms'][b][1] for a,b in root['disequalities'])
# All H5 witnesses and explicit map applications occur in the actual proof.
h5=[rr for rr in root['proof'] if rr['rule']=='H5'];h5pairs=[[C['terms'][x][1] for x in rr['args']] for rr in h5]
assert sorted(h5pairs)==[[42,40],[43,41]],h5pairs
maps=[rr for rr in root['proof'] if rr['rule']=='CALL' and rr['args'][0]=='conditionalExistentialMapWithVacuity']
assert sorted(C['terms'][rr['args'][1][0]][1] for rr in maps)==[42,43]
negative=[]
for j in range(len(root['disequalities'])):
 bad=copy.deepcopy(C);s=next(s for s in bad['templates'] if s['name']==name);del s['disequalities'][j]
 try:replay(bad)
 except (AssertionError,KeyError,IndexError):negative.append('guard_%02d'%j)
 else:raise AssertionError(('unused exported guard',j))
for mode in ('H5_reverse','wrong_witness_map','wrong_P_output','drop_source_typing','open_HYP','self_MP','wrong_GEN'):
 bad=copy.deepcopy(C);s=next(s for s in bad['templates'] if s['name']==name)
 if mode=='H5_reverse':next(rr for rr in s['proof'] if rr['rule']=='H5')['args'].reverse()
 elif mode=='wrong_witness_map':
  rr=next(rr for rr in s['proof'] if rr['rule']=='CALL' and rr['args'][0]=='conditionalExistentialMapWithVacuity');rr['args'][1][0]=next(k for k,t in enumerate(bad['terms']) if t==['NUM',40])
 elif mode=='wrong_P_output':s['output']=C['definitions']['P_source40']
 elif mode=='drop_source_typing':s['output']=C['terms'][root['output']][2]
 elif mode=='open_HYP':s['proof'][0]['rule']='HYP'
 elif mode=='self_MP':
  j=next(j for j,rr in enumerate(s['proof']) if rr['rule']=='MP');s['proof'][j]['args'][0]=j
 else:next(rr for rr in s['proof'] if rr['rule']=='GEN')['args'][0]=next(k for k,t in enumerate(bad['terms']) if t==['NUM',40])
 try:replay(bad)
 except (AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_NATIVE_TYPED_UNION_PASS','certificate_sha256':CP,'base_sha256':BP,'p_definition_sha256':PP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'templates':len(done),'root_rows':len(root['proof']),'root_tree_nodes':sizes[name],'root_tree_depth':depths[name],'root_guard_count':len(root['disequalities']),'actual_h5_witnesses':h5pairs,'definitions_exact':list(expected_defs),'lexical_substitution_checked':True,'raw_numeric_substitution_counterexample':True,'free_labels':sorted(free(Expected)),'negative_controls':negative,'scope':'Exact finite typed existential union supplier. No universal U closure or U nonempty certificate, kernel proof, or new arithmetic constants claimed.'}
pout=H/'native-empty-union-p-witness-independent-check.json';assert not pout.exists();pout.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
