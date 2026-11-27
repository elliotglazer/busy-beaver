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
 'outer':(H/'native-c2-gamma8-outer-alpha-certificate.json','a81297aed0286c54e0072ea0413c91cfa11a19320fb3ad87ade27d5a77bb9164'),
 'filter':(H/'native-c2-gamma8-filter-member-alpha-certificate.json','927d1d8e12e8e208d352966c3c66118233368cb487e55337cf8a6c73a9116b24'),
 'well_param':(H/'native-c2-shared-well26support27-v2-certificate.json','1bc77186dd6c655491d1b33eb90f9d4b963809fbbcfef419d21a8a2117f60597'),
 'well_output':(H/'native-c2-gamma2-output-well-certificate.json','6791463a9b0e6bf4d8bfa9c9b595ef95931ba7808e4ce8c978c443aea1fee6c7'),
 'well_second':(H/'native-c2-gamma2-second-param-well-certificate.json','f1464ef3192da8aac6bbfed69eb4f48566f28176e731b49c89a1e76f58d84a55'),
 'apps':(H/'native-c2-gamma2-shared-app-certificate.json','ebced80f458d0287c27727dde9c4b501e0ed9250d12f6c5794c30a694810660f'),
 'diagonal':(H/'native-c2-gamma8-inner-diag-app-certificate.json','eb3f6a846a38658b283ff23a04f695c6e31584f40d30c5594dcf561a529ef755'),
 'edge':(H/'native-c2-gamma8-inner-edge-app-certificate.json','01ddcac8af8e0c6cfc6e5cd7a74a5309730ca7ddc1ad44ca448cf87d53237166'),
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
old=ci(certs['outer'],certs['outer']['definitions']['OldAlignedP0Gamma8'])
middle=ci(certs['outer'],certs['outer']['definitions']['OuterRenamedGamma8'])
target=ci(xc,11292)
filter_old=ci(certs['filter'],certs['filter']['definitions']['OldAlignedGamma8Filter'])
filter_partial=ci(certs['filter'],certs['filter']['definitions']['MembersRenamedGamma8Filter'])
filter_actual=ci(xc,11267)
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
register('diagonal','gamma8InnerDiagonalRowToCanonical',(lt('NUM',26),))
register('diagonal','gamma8InnerDiagonalCanonicalToRow',(lt('NUM',26),))
register('edge','gamma8InnerEdgeRowToCanonical',(lt('NUM',28),))
register('edge','gamma8InnerEdgeCanonicalToRow',(lt('NUM',28),))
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
  p=call_closed('filter','gamma8FilterToMembersRenamed')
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
p=call_closed('outer','oldAlignedGamma8ToOuterRenamedGamma8')
assert rows[p]['formula']==lt('I',old,middle)
q=prove(middle,target);last=compose_closed(p,q);output=lt('I',old,target)
assert rows[last]['formula']==output

# Definition-only source check. It does not authorize an inference by renaming.
def source_aligned_gamma0(c,i):
 memo={}
 def go(j,bound):
  key=(j,bound)
  if key in memo:return memo[key]
  t=c['terms'][j];k=t[0]
  if k=='NUM':assert t[1] in (0,1);z=lt(*t)
  elif k=='I':z=lt('I',go(t[1],bound),go(t[2],bound))
  elif k=='Q':
   v=c['terms'][t[1]];assert v[0]=='NUM'
   z=lt('Q',lt(*v),go(t[2],bound|frozenset((v[1],))))
  else:
   assert k=='R'
   def label(n):
    v=c['terms'][n];assert v[0]=='NUM'
    return lt('NUM',24 if v[1]==17 and 17 not in bound else v[1])
   z=lt('R',label(t[1]),label(t[2]))
  memo[key]=z;return z
 return go(i,frozenset())
assert old==source_aligned_gamma0(wc,7161)
pins={alias:pin for alias,(_,pin) in spec.items()};pins['ops']=OPIN
link={'format':'concrete-c2-gamma8-linked-native-dag-v1','parent_pins':pins,'terms':local,'proof':rows,'endpoint':last,'output':output,'definitions':{'OldAlignedGamma8':old,'OuterRenamedGamma8':middle,'ActualGamma8':target,'OldAlignedFilter':filter_old,'MembersRenamedGamma8Filter':filter_partial,'ActualFilter':filter_actual},'full_x0_sha256':XPIN,'whole_witness_sha256':WPIN,'actual_gamma8_source_term':11292,'old_gamma8_source_term':7161,'meaning':'Complete forward Gamma8 clause conversion by concrete native CALL/MP/closed-GEN reuse of fully replayed finite parents. Linked DAG only; no full P0/P/U or kernel theorem.'}
def check(c):
 assert c['parent_pins']==pins and c['terms']==local and c['definitions']==link['definitions']
 assert c['full_x0_sha256']==XPIN and c['whole_witness_sha256']==WPIN
 assert (c['actual_gamma8_source_term'],c['old_gamma8_source_term'])==(11292,7161)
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
bad('wrong source clause',lambda c:c.__setitem__('actual_gamma8_source_term',11048))
bad('replace Gamma8 by different inner-edge clause',lambda c:c.__setitem__('output',lt('I',old,ci(xc,11398))))
bad('wrong final formula',lambda c:c.__setitem__('output',lt('NUM',1)))
bad('wrong final dependency',lambda c:c['proof'][-1]['args'].__setitem__(1,0))
lraw=(json.dumps(link,separators=(',',':'))+'\n').encode();assert len(lraw)<3*2**20 and time.monotonic()-start<25
destination=Path(__file__).resolve().parent
for name,raw in [('native-c2-gamma8-linked-certificate.json',lraw)]:
 path=destination/name;assert not path.exists();path.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'COMPLETE_GAMMA8_LINKED_NATIVE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','linked_sha256':hashlib.sha256(lraw).hexdigest(),'linked_bytes':len(lraw),'operations_sha256':OPIN,'operations_bytes':len(oraw),'local_terms':len(local),'linked_rows':len(rows),'counts':counts,'parents':pins,'negative_controls':negative,'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':link['meaning']}
out=destination/'native-c2-gamma8-linked-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))

