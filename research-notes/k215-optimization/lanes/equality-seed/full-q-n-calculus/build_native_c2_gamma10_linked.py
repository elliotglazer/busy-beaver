from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
H=ROOT/'lanes/equality-seed/full-q-n-calculus';S=ROOT/'lanes/k-schema/viable-alternative';M=ROOT/'lanes/logical-basis/bb195-metatheory';QDIR=ROOT/'lanes/q-machine/viable-alternative'
start=time.monotonic()
def load(path,pin):
 raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
BASEPIN='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
XPIN='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
WPIN='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
spec={
 'outer':(H/'native-c2-gamma10-outer-alpha-certificate.json','c16f3c4f5be3bab941989600440ef2c378527b178e2e2f4aad18ac77fdc9059e'),
 'filter':(H/'native-c2-gamma10-filter-member-alpha-certificate.json','9a9ca97c452f7a07b5ddffcfa477e136c321e22d9f672dd9594fe5a0b213bad5'),
 'well_param':(H/'native-c2-shared-well26support27-v2-certificate.json','1bc77186dd6c655491d1b33eb90f9d4b963809fbbcfef419d21a8a2117f60597'),
 'well_output':(H/'native-c2-gamma2-output-well-certificate.json','6791463a9b0e6bf4d8bfa9c9b595ef95931ba7808e4ce8c978c443aea1fee6c7'),
 'well_second':(H/'native-c2-gamma2-second-param-well-certificate.json','f1464ef3192da8aac6bbfed69eb4f48566f28176e731b49c89a1e76f58d84a55'),
 'apps':(H/'native-c2-gamma2-shared-app-certificate.json','ebced80f458d0287c27727dde9c4b501e0ed9250d12f6c5794c30a694810660f'),
 'edge':(H/'native-c2-gamma9-inner-edge-app-certificate.json','27cb7337c33983697165377ac92a3602424026d790afe3136ec281237d138ea5'),
 'domains':(QDIR/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089')}
certs={alias:load(path,pin) for alias,(path,pin) in spec.items()}
base=load(S/'native-neighborhood-probe-change-certificate.json',BASEPIN);prefix=copy.deepcopy(base)
xc=load(S/'x0-full-definition-block-v1.json',XPIN);wc=load(S/'native-c2-whole-witness-coordinate-certificate.json',WPIN)
OPIN='6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a'
opath=H/'native-gamma0-congruence-operations-certificate.json'
ops=load(opath,OPIN);oraw=opath.read_bytes()
certs['ops']=ops
reader=H/'review_native_r00_erasure.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='92919e8e1571540dcc260f45f77c9b74a5223fd472f72a2ea059bcb53d4b7b35'
part=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 part.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=part,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
verified={}
for alias,c in certs.items():
 assert time.monotonic()-start<25
 assert not any(r['rule']=='CODE_ALIAS_R00' for s in c['templates'] for r in s['proof'])
 done,sizes,depths,counts=replay(c)
 verified[alias]={'schemas':{s['name']:s for s in c['templates']},'sizes':sizes,'depths':depths}
local=[];lix={}
def lt(k,*args):
 item=(k,*args)
 if item not in lix:
  assert len(local)<12000;lix[item]=len(local);local.append(list(item))
 return lix[item]
def ci(c,i,binding=None):
 binding=binding or {};memo={}
 def go(j):
  if j in binding:return binding[j]
  if j in memo:return memo[j]
  t=c['terms'][j]
  if t[0] in ('I','Q','R','E'):z=lt(t[0],go(t[1]),go(t[2]))
  else:assert t[0]=='NUM',('unbound parameter',t);z=lt(*t)
  memo[j]=z;return z
 return go(i)
def call_formula(alias,name,args):
 s=verified[alias]['schemas'][name];assert len(args)==len(s['parameters']) and not s['guards']
 binding=dict(zip(s['parameters'],args))
 for a,b in s['disequalities']:
  u=local[ci(certs[alias],a,binding)];v=local[ci(certs[alias],b,binding)]
  assert u[0]==v[0]=='NUM' and u[1]!=v[1]
 return ci(certs[alias],s['output'],binding)
rows=[]
def call_closed(alias,name,args=()):
 f=call_formula(alias,name,list(args));rows.append({'rule':'CALL','parent':alias,'export':name,'args':list(args),'formula':f});return len(rows)-1
def mp_closed(p,q):
 a=local[rows[p]['formula']];assert a[0]=='I' and a[1]==rows[q]['formula']
 rows.append({'rule':'MP','args':[p,q],'formula':a[2]});return len(rows)-1
def gen_closed(label,p):
 assert local[label][0]=='NUM'
 rows.append({'rule':'GEN','args':[label,p],'formula':lt('Q',label,rows[p]['formula'])});return len(rows)-1
def compose_closed(p,q):
 a=local[rows[p]['formula']];b=local[rows[q]['formula']];assert a[0]==b[0]=='I' and a[2]==b[1]
 h=call_closed('ops','composition',(a[1],a[2],b[2]));return mp_closed(mp_closed(h,p),q)
old=ci(certs['outer'],certs['outer']['definitions']['OldAlignedP0Gamma10'])
middle=ci(certs['outer'],certs['outer']['definitions']['OuterRenamedGamma10'])
target=ci(xc,11454)
filter_old=ci(certs['filter'],certs['filter']['definitions']['OldAlignedGamma10Filter'])
filter_partial=ci(certs['filter'],certs['filter']['definitions']['MembersRenamedGamma10Filter'])
filter_actual=ci(xc,11429)
leaves={}
def register(alias,name,args=()):
 f=call_formula(alias,name,list(args));node=local[f];assert node[0]=='I';leaves[(node[1],node[2])]=(alias,name,args)
register('well_param','actual9850ToOldWell26Support27')
register('well_output','oldWell30Support31ToActual10861')
register('well_second','actual10037ToOldWell28Support29')
for n in range(26,32):
 register('domains','domain'+str(n)+'_toActual');register('domains','domain'+str(n)+'_toFixed')
for n in (24,30):
 register('apps','gamma2AppRowToCanonical',(lt('NUM',n),))
 register('apps','gamma2CanonicalAppToRow',(lt('NUM',n),))
register('edge','gamma9InnerEdgeRowToCanonical',(lt('NUM',26),))
register('edge','gamma9InnerEdgeCanonicalToRow',(lt('NUM',26),))
register('edge','gamma9InnerEdgeRowToCanonical',(lt('NUM',28),))
register('edge','gamma9InnerEdgeCanonicalToRow',(lt('NUM',28),))
for n in (32,33,34):
 register('domains','domainProbe2ToFresh',(lt('NUM',n),lt('NUM',n+1)))
 register('domains','domainFreshToProbe2',(lt('NUM',n),lt('NUM',n+1)))
register('ops','neighborhoodProbe100To4096',(lt('NUM',32),lt('NUM',33)))
register('ops','neighborhoodProbe4096To100',(lt('NUM',32),lt('NUM',33)))
counts={}
@lru_cache(None)
def prove(a,b):
 assert time.monotonic()-start<25
 if a==b:
  counts['identity']=counts.get('identity',0)+1
  return call_closed('ops','gamma0Identity',(a,))
 if (a,b) in leaves:
  counts['source_leaf']=counts.get('source_leaf',0)+1
  alias,name,args=leaves[(a,b)];return call_closed(alias,name,args)
 if a==filter_old and b==filter_actual:
  counts['filter_core']=counts.get('filter_core',0)+1
  p=call_closed('filter','gamma10FilterToMembersRenamed')
  return compose_closed(p,prove(filter_partial,b))
 s,t=local[a],local[b];assert s[0]==t[0],('uncovered kinds',s[0],t[0],a,b)
 if s[0]=='I':
  p=prove(t[1],s[1]);q=prove(s[2],t[2])
  h=call_closed('ops','gamma0ImplicationCongruence',(s[1],t[1],s[2],t[2]))
  return mp_closed(mp_closed(h,p),q)
 assert s[0]=='Q' and s[1]==t[1],('uncovered leaf',a,b,s[:2],t[:2])
 p=prove(s[2],t[2]);g=gen_closed(s[1],p)
 h=call_closed('ops','distribution',(s[2],t[2],s[1]))
 return mp_closed(h,g)
p=call_closed('outer','oldAlignedGamma10ToOuterRenamedGamma10')
assert rows[p]['formula']==lt('I',old,middle)
q=prove(middle,target);last=compose_closed(p,q);output=lt('I',old,target)
assert rows[last]['formula']==output

# Definition-only whole-P0 capture-safe intake. No renaming inference is added.
driver=S/'build_native_recursive_example.py'
assert hashlib.sha256(driver.read_bytes()).hexdigest()=='03b85864995b80f6248d2ae93c03b2bc5b3f4ea2aa587be18bf1f2ce9fddb5b3'
exec(compile(ast.Module(body=[n for n in ast.parse(driver.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in {'labs','fv','subst'}],type_ignores=[]),str(driver),'exec'))
def source_ast(c,j):
 ts=c['terms']
 @lru_cache(None)
 def go(i):
  t=ts[i]
  if t==['NUM',1]:return ('F',)
  if t[0]=='R':
   assert ts[t[1]][0]==ts[t[2]][0]=='NUM'
   return ('R',ts[t[1]][1],ts[t[2]][1])
  if t[0]=='I':return ('I',go(t[1]),go(t[2]))
  assert t[0]=='Q' and ts[t[1]][0]=='NUM'
  return ('Q',ts[t[1]][1],go(t[2]))
 return go(j)
def ast_to_local(a):
 if a[0]=='F':return lt('NUM',1)
 if a[0]=='R':return lt('R',lt('NUM',a[1]),lt('NUM',a[2]))
 if a[0]=='I':return lt('I',ast_to_local(a[1]),ast_to_local(a[2]))
 assert a[0]=='Q';return lt('Q',lt('NUM',a[1]),ast_to_local(a[2]))
def split11(a):
 out=[]
 for _ in range(10):
  assert a[0]=='I' and a[2]==('F',) and a[1][0]=='I'
  t=a[1];assert t[2][0]=='I' and t[2][2]==('F',)
  out.append(t[1]);a=t[2][1]
 return out+[a]
common=subst(source_ast(wc,7385),17,24)
intake=split11(common)[10]
assert intake[0:2]==('Q',101) and fv(intake)=={1,24}
assert intake==('Q',101,subst(subst(source_ast(wc,7354),24,101),17,24))
assert intake==subst(source_ast(wc,7355),17,24)
assert old==ast_to_local(intake)
assert common==subst(common,20,25)
pins={alias:pin for alias,(_,pin) in spec.items()};pins['ops']=OPIN
link={'format':'concrete-c2-gamma10-linked-native-dag-v1','parent_pins':pins,'terms':local,'proof':rows,'endpoint':last,'output':output,'definitions':{'OldAlignedGamma10':old,'OuterRenamedGamma10':middle,'ActualGamma10':target,'OldAlignedFilter':filter_old,'MembersRenamedGamma10Filter':filter_partial,'ActualFilter':filter_actual},'full_x0_sha256':XPIN,'whole_witness_sha256':WPIN,'actual_gamma10_source_term':11454,'old_gamma10_source_term':7355,'intake':'Last conjunct of capture-safe S(whole old P0_7385,17,24), outer101','common_old_p0_source_term':7385,'meaning':'Complete forward Gamma10 clause conversion by concrete native CALL/MP/closed-GEN reuse of fully replayed finite parents. Linked DAG only; no full P0/P/U or kernel theorem.'}
def check(c):
 assert c['parent_pins']==pins and c['terms']==local and c['definitions']==link['definitions']
 assert c['full_x0_sha256']==XPIN and c['whole_witness_sha256']==WPIN
 assert (c['actual_gamma10_source_term'],c['old_gamma10_source_term'])==(11454,7355)
 done=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':f=call_formula(r['parent'],r['export'],r['args'])
  elif r['rule']=='MP':
   a,b=r['args'];assert 0<=a<j and 0<=b<j
   t=local[done[a]];assert t[0]=='I' and t[1]==done[b];f=t[2]
  else:
   assert r['rule']=='GEN';label,p=r['args'];assert 0<=p<j and local[label][0]=='NUM'
   f=lt('Q',label,done[p])
  assert f==r['formula'];done.append(f)
 assert c['endpoint']==len(done)-1 and done[c['endpoint']]==c['output']==output
check(link)
negative=[]
def bad(name,edit):
 c=copy.deepcopy(link);edit(c)
 try:check(c)
 except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError('negative accepted '+name)
bad('wrong parent hash',lambda c:c['parent_pins'].__setitem__('domains','0'*64))
bad('invented axiom',lambda c:c['proof'][0].__setitem__('rule','AXIOM'))
bad('unverified external export',lambda c:c['proof'][0].__setitem__('export','invented'))
mi=next(i for i,r in enumerate(rows) if r['rule']=='MP')
bad('MP forward reference',lambda c:c['proof'][mi]['args'].__setitem__(0,len(rows)))
gi=next(i for i,r in enumerate(rows) if r['rule']=='GEN')
bad('GEN forward reference',lambda c:c['proof'][gi]['args'].__setitem__(1,len(rows)))
bad('GEN wrong binder',lambda c:c['proof'][gi]['args'].__setitem__(0,lt('NUM',1)))
bad('wrong source clause',lambda c:c.__setitem__('actual_gamma10_source_term',11048))
bad('replace Gamma10 by Gamma8 diagonal-edge clause',lambda c:c.__setitem__('output',lt('I',old,ci(xc,11292))))
bad('omit capture-safe intake',lambda c:c.__setitem__('output',lt('I',ci(wc,7355),target)))
bad('wrong final formula',lambda c:c.__setitem__('output',lt('NUM',1)))
bad('wrong final dependency',lambda c:c['proof'][-1]['args'].__setitem__(1,0))
lraw=(json.dumps(link,separators=(',',':'))+'\n').encode();assert len(lraw)<3*2**20 and time.monotonic()-start<25
destination=Path(__file__).resolve().parent
for name,raw in [('native-c2-gamma10-linked-certificate.json',lraw)]:
 path=destination/name;assert not path.exists();path.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'COMPLETE_GAMMA10_LINKED_NATIVE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','linked_sha256':hashlib.sha256(lraw).hexdigest(),'linked_bytes':len(lraw),'operations_sha256':OPIN,'operations_bytes':len(oraw),'local_terms':len(local),'linked_rows':len(rows),'counts':counts,'parents':pins,'negative_controls':negative,'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':link['meaning']}
out=destination/'native-c2-gamma10-linked-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))

