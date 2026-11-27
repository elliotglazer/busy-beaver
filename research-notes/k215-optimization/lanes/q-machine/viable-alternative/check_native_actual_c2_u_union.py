"""Bounded producer endpoint and negative checks; independent review remains required."""
from pathlib import Path
from functools import lru_cache
import json,hashlib,copy,ast,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory'
start=time.monotonic()
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576;assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(H/'native-actual-c2-u-union-certificate.json','75a117a822fecf5063d569d8852a543e7ec47168a6458a2f68cc5a814a790e5a')
P=load(H/'native-actual-c2-u-output-app-certificate.json','ed7f0a1552ffc268450464390b051bd770177cedac96fece355146222cb81adc')
O=load(K/'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad')
S=load(K/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')
assert C['terms'][:len(P['terms'])]==P['terms'];assert C['templates'][:99]==P['templates'];assert len(C['templates'])==100
# Compare complete formulas via shared canonical tuples. Free-role alignment is
# lexical and is checked only as the local formula's definition, never as a rule.
pool=[];ix={}
def mk(*t):
 if t not in ix:ix[t]=len(pool);pool.append(t)
 return ix[t]
def parse(c,i,m=()):
 ts=c['terms'];mapping=dict(m)
 @lru_cache(None)
 def go(j,scope):
  t=ts[j];tag=t[0]
  if tag=='NUM':assert t[1]==1;return mk('F')
  if tag=='R':
   ns=[ts[k][1]for k in t[1:]];assert all(n>0 for n in ns)
   return mk('R',*(mapping.get(n,n)if n not in scope else n for n in ns))
  if tag=='I':return mk('I',go(t[1],scope),go(t[2],scope))
  assert tag=='Q';z=ts[t[1]][1];assert z>0
  return mk('Q',z,go(t[2],tuple(sorted(set(scope)|{z}))))
 return go(i,())
a=parse(O,12608,((40,24),(42,26)));b=parse(S,13175)
s=C['templates'][-1];assert s['name']=='fixedUnion22_24_26ToActualC2Union';assert not s['parameters']and not s['guards']
assert parse(C,s['output'])==mk('I',a,b)
assert parse(C,C['definitions']['fixed_Union22_24_26'])==a;assert parse(C,C['definitions']['actual_C2_Union13175'])==b
@lru_cache(None)
def fv(i):
 t=pool[i]
 if t[0]=='F':return frozenset()
 if t[0]=='R':return frozenset(t[1:])
 if t[0]=='I':return fv(t[1])|fv(t[2])
 return fv(t[2])-{t[1]}
assert fv(a)==fv(b)=={1,22,24,26}
# Capturing either replacement would change FV and is rejected by exact source binding.
assert parse(O,12608,((40,6),(42,26)))!=a
imports=[r['args'][0]for r in s['proof']if r['rule']=='CALL'];assert 'fixedUOutputAppToActualC2UOutputApp'in imports;assert 'actualC2UOutputAppToFixedUOutputApp'in imports
assert all(C['terms'][x][0]==C['terms'][y][0]=='NUM'and C['terms'][x][1]!=C['terms'][y][1]for x,y in s['disequalities'])
p=M/'check-native-library-q218.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
for st in ast.parse(p.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(p)};exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay'];done,sizes,depths,counts=replay(C);assert len(done)==100 and not counts.get('CODE_ALIAS_R00',0)
neg=[]
for mode in ('reverse_endpoint','drop_guard','open_HYP','self_MP','bad_GEN','drop_output_App_forward','drop_output_App_reverse','replace_child_with_axiom','wrong_child_guard'):
 assert time.monotonic()-start<25;bad=copy.deepcopy(C);t=bad['templates'][-1]
 if mode=='reverse_endpoint':t['output']=C['definitions']['actual_C2_Union13175']
 elif mode=='drop_guard':del t['disequalities'][0]
 elif mode=='open_HYP':t['proof'][0]['rule']='HYP'
 elif mode=='self_MP':
  j=next(j for j,r in enumerate(t['proof'])if r['rule']=='MP');t['proof'][j]['args'][1]=j
 elif mode=='bad_GEN':
  r=next(r for r in t['proof']if r['rule']=='GEN');r['args'][0]=next(i for i,z in enumerate(C['terms'])if z==['NUM',26])
 elif mode.startswith('drop_output_App'):
  name='fixedUOutputAppToActualC2UOutputApp'if mode.endswith('forward')else'actualC2UOutputAppToFixedUOutputApp';del bad['templates'][next(i for i,z in enumerate(bad['templates'])if z['name']==name)]
 elif mode=='replace_child_with_axiom':bad['templates'][97]['proof']=[{'rule':'AXIOM','args':[],'formula':bad['templates'][97]['output']}];bad['templates'][97]['endpoint']=0
 else:del bad['templates'][97]['disequalities'][0]
 try:replay(bad)
 except(AssertionError,KeyError,IndexError):neg.append(mode)
 else:raise AssertionError(('accepted negative',mode))
report={'status':'PRODUCER_STRICT_NATIVE_AND_SOURCE_CHECK_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256((H/'native-actual-c2-u-union-certificate.json').read_bytes()).hexdigest(),'templates':len(done),'root_rows':len(s['proof']),'guards':len(s['disequalities']),'parent_exact':True,'both_output_App_directions_consumed':True,'old_source_union':12608,'actual_source_union':13175,'local_free_role_map':[[40,24],[42,26]],'member_alpha':[ [6,28],[7,29] ],'free_labels':sorted(fv(a)),'negative_controls':neg,'seconds':time.monotonic()-start,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Only forward union at identical free relation labels. No whole U, P conversion, outer S/T alpha or kernel claim.'}
with(H/'native-actual-c2-u-union-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
