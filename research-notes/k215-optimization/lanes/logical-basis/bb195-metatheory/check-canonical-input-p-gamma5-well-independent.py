"""Independent source and native review of the Gamma5 Well comparison."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';START=time.monotonic()
p=H/'check-canonical-input-p-gamma5-inner-domain-prefix-independent.py';SR='c4879fa888f7e592df6b426203945c6075c8827bcc0db527d182597d36fbe551';assert hashlib.sha256(p.read_bytes()).hexdigest()==SR
text=p.read_text(encoding='utf-8-sig');assert text.count('\nPINS=')==1;e={'__file__':str(p)};exec(compile(text.split('\nPINS=')[0],str(p),'exec'),e)
ts=e['ts'];mk=e['mk'];N=e['N'];I=e['I'];Q=e['Q'];F=e['F'];imp=e['imp'];it=e['it'];local=e['local'];load=e['load'];fv=e['fv'];both=e['both'];ex=e['ex'];AND=e['AND'];EX=e['EX']
INNER_A=e['B'];INNER_B=e['ultimate'];A,FILTER_A=both(e['inner']);B,FILTER_B=both(e['last'])
d1,j=both(ex(INNER_A,30));d2,tail=both(ex(j,31));d1b,j=both(ex(INNER_B,30));d2b,last=both(ex(j,31))
assert d1==d1b and d2==d2b and tail==AND(A,FILTER_A)and last==AND(B,FILTER_B)
assert A!=B and FILTER_A!=FILTER_B and fv(A)==fv(B)=={1,30,31}and fv(INNER_A)==fv(INNER_B)=={1,26,28,29}
wit=e['e'];domain=wit['e'];outer=domain['e'];COMMON=outer['A'];ULTIMATE=outer['ultimate']
def source_value(key):
 seen=set();values=set()
 def visit(d):
  if id(d)in seen:return
  seen.add(id(d))
  if key in d:values.add(d[key])
  for k in('e','g'):
   if k in d and isinstance(d[k],dict):visit(d[k])
 visit(e);assert len(values)==1,(key,values);return next(iter(values))
OLDU=source_value('oldU');NEWU=source_value('newU')
@lru_cache(None)
def normal(j,context=()):
 t=ts[j]
 if t[0]=='NUM':assert j==F;return('F',)
 if t[0]=='R':
  out=[]
  for v in t[1:]:
   assert ts[v][0]=='NUM';z=ts[v][1];out.append(('b',context.index(z))if z in context else('f',z))
  return('R',*out)
 if t[0]=='I':return('I',normal(t[1],context),normal(t[2],context))
 assert t[0]=='Q'and ts[t[1]][0]=='NUM';return('Q',normal(t[2],(ts[t[1]][1],)+context))
assert normal(A)==normal(B)
binder_pairs=set()
@lru_cache(None)
def paired(a,b):
 x,y=ts[a],ts[b];assert x[0]==y[0]
 if x[0]in('NUM','R'):return
 if x[0]=='Q':binder_pairs.add((ts[x[1]][1],ts[y[1]][1]));paired(x[2],y[2])
 else:paired(x[1],y[1]);paired(x[2],y[2])
paired(A,B)
IPIN='0a8a8092e79c9e514aba4be2db2b16a768ccac109b3105553a27976b3cacce31';inner=load(E/'native-canonical-u-input-p-gamma5-inner-domain-prefix-certificate.json',IPIN)
assert INNER_A==it(inner,inner['definitions']['OutputInnerDomainsAlignedGamma5'])and INNER_B==it(inner,inner['definitions']['UltimateInnerTarget'])
LP='efc3fc85bab02ec7bebf994323d16122f2e8fc50ac7f418cedf74dff7b7daeca';BASE='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
C=load(E/'native-canonical-u-input-p-gamma5-well-certificate.json',LP);parent=load(K/'native-neighborhood-probe-change-certificate.json',BASE)
expected={'RetainedCanonicalWell':A,'TargetIntermediateWell':B,'CanonicalFilterRetained':FILTER_A,'TargetFilterUnproved':FILTER_B,'InputInnerDomainsAlignedGamma5':INNER_A,'UltimateInnerTarget':INNER_B,'CommonCanonicalGamma5':COMMON,'UltimateIntermediateGamma5':ULTIMATE,'IntermediateWholeU':OLDU,'CanonicalC1U9325':NEWU}
UP='ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7';DP='d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
p=H/'check-native-library-q218.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
for st in ast.parse(p.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(p)};exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay']
def check(c):
 assert time.monotonic()-START<25
 assert(c['source_U_pin'],c['field_intake_pin'],c['canonical_X0_pin'],c['inner_domain_pin'],c['parent_certificate_sha256'])==(UP,DP,XP,IPIN,BASE)
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 assert len(c['templates'])==98 and c['templates'][:97]==parent['templates']and c['terms'][:len(parent['terms'])]==parent['terms']
 assert {k:it(c,j)for k,j in c['definitions'].items()}==expected
 r=c['templates'][-1];assert c['roots']==[r['name']]==['canonicalInputPGamma5RetainedWellToIntermediateWell']and not r['parameters']and not r['guards']and it(c,r['output'])==I(A,B)
 assert all(c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]for a,b in r['disequalities'])
 d,sz,de,ct=replay(c);assert not ct.get('CODE_ALIAS_R00',0);return d,sz,de,ct
done,sz,de,counts=check(C);negative=[]
def put(c,j):
 tt=c['terms'];ix={tuple(t):k for k,t in enumerate(tt)}
 @lru_cache(None)
 def go(v):
  t=ts[v];z=t if t[0]=='NUM'else(t[0],go(t[1]),go(t[2]))
  if z not in ix:ix[z]=len(tt);tt.append(list(z))
  return ix[z]
 return go(j)
def reject(name,edit,native=False):
 assert time.monotonic()-START<25;bad=copy.deepcopy(C);edit(bad)
 try:replay(bad)if native else check(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('accepted corruption',name))
for n in(0,47,94):reject('missing representative guard '+str(n),lambda c,n=n:c['templates'][-1]['disequalities'].pop(n),True)
reject('open HYP',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'),True)
def selfmp(c):
 j=next(j for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP');c['templates'][-1]['proof'][j]['args'][0]=j
reject('self MP',selfmp,True)
def badgen(c):next(r for r in c['templates'][-1]['proof']if r['rule']=='GEN')['args'][0]=put(c,N(30))
reject('wrong GEN',badgen,True)
reject('raw alpha rule',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','ALPHA'),True)
for name,f in [('reverse Well direction',I(B,A)),('unconditional target',B),('whole inner endpoint',I(INNER_A,INNER_B)),('filter arrow overclaim',I(FILTER_A,FILTER_B)),('source replaced by filter',I(FILTER_A,B))]:reject(name,lambda c,f=f:c['templates'][-1].__setitem__('output',put(c,f)))
reject('source field changed',lambda c:c['definitions'].__setitem__('RetainedCanonicalWell',put(c,B)))
reject('target field changed',lambda c:c['definitions'].__setitem__('TargetIntermediateWell',put(c,A)))
reject('retained filter changed',lambda c:c['definitions'].__setitem__('CanonicalFilterRetained',put(c,FILTER_B)))
reject('wrong inner-domain pin',lambda c:c.__setitem__('inner_domain_pin','0'*64))
reject('changed inherited axiom',lambda c:c['templates'][0].__setitem__('output',put(c,F)))
assert len(negative)==17 and time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_CANONICAL_GAMMA5_WELL_PASS','certificate_sha256':LP,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_reader_sha256':SR,'inner_domain_pin':IPIN,'definition_ids':[C['definitions']['RetainedCanonicalWell'],C['definitions']['TargetIntermediateWell']],'alpha_equivalent_source_shapes':True,'binder_pairs':sorted(map(list,binder_pairs)),'free':[1,30,31],'templates':len(done),'root_rows':len(C['templates'][-1]['proof']),'guards':len(C['templates'][-1]['disequalities']),'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact covariant Well field only. Selected graph/support and all typed scopes preserved. Canonical filter and ultimate inner/Gamma5/P/U conclusions remain separate.'}
raw=(json.dumps(report,indent=2)+'\n').encode();(H/'canonical-input-p-gamma5-well-independent-check.json').write_bytes(raw);print(raw.decode())
