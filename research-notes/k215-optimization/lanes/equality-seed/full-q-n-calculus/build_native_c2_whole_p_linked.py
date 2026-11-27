from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,gc,hashlib,json,time
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
H=ROOT/'lanes/equality-seed/full-q-n-calculus';S=ROOT/'lanes/k-schema/viable-alternative';QDIR=ROOT/'lanes/q-machine/viable-alternative'
start=time.monotonic()
def load(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin
 return json.loads(raw)
p0path=H/'build_native_c2_shallow_p0_linked_v2.py';p0gen='7bb66eafd171daa025e707e522b8c7d651d423c786afb4a902eab96cc9648f1d'
assert hashlib.sha256(p0path.read_bytes()).hexdigest()==p0gen
prefix=[]
for st in ast.parse(p0path.read_text()).body:
 prefix.append(st)
 if isinstance(st,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='raw' for t in st.targets):break
else:raise AssertionError('missing no-write boundary')
e={'__file__':str(p0path)};exec(compile(ast.Module(body=prefix,type_ignores=[]),str(p0path),'exec'),e)
P0PIN='55f68595bc10c81511b7ccda05be3ac6da13b42e0946d949920a40a8a3c7d59b'
assert hashlib.sha256(e['raw']).hexdigest()==P0PIN
p0=load(H/'native-c2-shallow-p0-linked-certificate.json',P0PIN);e['check'](p0)
del e;gc.collect()
spec={
'outer':(H/'native-c2-whole-p-both-outer-certificate.json','a253d7f2ea526294fe87cf1fb8c02f41e3e965518c8f4e6a45020c3355a920b9'),
'well':(QDIR/'native-u-input-well24support25-certificate.json','516eda7541ff4751c5f7db988c6ca1a2f28b13edd940b861502d410e5bb2bf71'),
'subset':(H/'native-actual-c2-p-subset-conversion-certificate.json','7469577da4bb669742505b042982ba9d4cba970aac7334b13b2d93c6a0104a23'),
'domains':(QDIR/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
'ops':(H/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
certs={a:load(p,h) for a,(p,h) in spec.items()}
reader=H/'review_native_r00_erasure.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='92919e8e1571540dcc260f45f77c9b74a5223fd472f72a2ea059bcb53d4b7b35'
part=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 part.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=part,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
schemas={};checks=[]
for a,c in certs.items():
 assert time.monotonic()-start<25
 assert not any(r['rule']=='CODE_ALIAS_R00' for s in c['templates'] for r in s['proof'])
 replay(c);schemas[a]={s['name']:s for s in c['templates']};checks.append({'parent':a,'native_templates':len(c['templates'])})
XPIN='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';WPIN='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
xc=load(S/'x0-full-definition-block-v1.json',XPIN);wc=load(S/'native-c2-whole-witness-coordinate-certificate.json',WPIN)
local=[];lix={}
def lt(k,*args):
 t=(k,*args)
 if t not in lix:assert len(local)<12000;lix[t]=len(local);local.append(list(t))
 return lix[t]
def ci(c,i,binding=None):
 binding=binding or {};memo={}
 def go(j):
  if j in binding:return binding[j]
  if j in memo:return memo[j]
  t=c['terms'][j]
  if t[0] in ('I','Q','R','E'):z=lt(t[0],go(t[1]),go(t[2]))
  else:assert t[0]=='NUM';z=lt(*t)
  memo[j]=z;return z
 return go(i)
def call_formula(a,name,args):
 s=schemas[a][name];assert len(s['parameters'])==len(args) and not s['guards']
 bd=dict(zip(s['parameters'],args))
 for x,y in s['disequalities']:
  u,v=local[ci(certs[a],x,bd)],local[ci(certs[a],y,bd)]
  assert u[0]==v[0]=='NUM' and u[1]!=v[1]
 return ci(certs[a],s['output'],bd)
old=ci(wc,7415);target=ci(xc,11490)
assert old==ci(certs['outer'],certs['outer']['definitions']['OriginalP7415'])
middle=ci(certs['outer'],certs['outer']['definitions']['OuterAlignedOldP24_25'])
p0formula=ci(p0,p0['output']);p0old,p0actual=local[p0formula][1:]
assert p0old==ci(certs['outer'],certs['outer']['definitions']['CommonCaptureSafeP0'])
def p_parts(i,labels):
 d=[]
 for v in labels:
  q=local[i];assert q[0]=='Q' and local[q[1]]==['NUM',v]
  b=local[q[2]];assert b[0]=='I';d.append(b[1]);i=b[2]
 b=local[i];assert b[0]=='I';well,i=b[1:]
 b=local[i];assert b[0]=='I';sub,p0=b[1:]
 return d+[well,sub,p0]
oldparts=p_parts(middle,(24,25));newparts=p_parts(target,(24,25))
assert oldparts[-1]==p0old and newparts[-1]==p0actual
assert newparts[2]==ci(xc,9788) and newparts[3]==ci(xc,10738)
leaves={}
def register(a,name,args=()):
 f=call_formula(a,name,list(args));t=local[f];assert t[0]=='I';leaves[(t[1],t[2])]=(a,name,args)
register('domains','domain24_toFixed');register('domains','domain25_toFixed')
register('well','actual9788ToOldWell24Support25')
register('subset','actualC2PSubsetToOldAlignedSubset')
for n in range(4):assert (newparts[n],oldparts[n]) in leaves,('guard',n)
rows=[]
def call(a,name,args=()):
 f=call_formula(a,name,list(args));rows.append({'rule':'CALL','parent':a,'export':name,'args':list(args),'formula':f});return len(rows)-1
def mp(p,q):
 t=local[rows[p]['formula']];assert t[0]=='I' and t[1]==rows[q]['formula']
 rows.append({'rule':'MP','args':[p,q],'formula':t[2]});return len(rows)-1
def gen(x,p):
 assert local[x][0]=='NUM';rows.append({'rule':'GEN','args':[x,p],'formula':lt('Q',x,rows[p]['formula'])});return len(rows)-1
def compose(p,q):
 a,b=local[rows[p]['formula']],local[rows[q]['formula']]
 assert a[0]==b[0]=='I' and a[2]==b[1]
 return mp(mp(call('ops','composition',(a[1],a[2],b[2])),p),q)
@lru_cache(None)
def prove(a,b):
 assert time.monotonic()-start<25
 if (a,b)==(p0old,p0actual):
  rows.append({'rule':'IMPORT_CHECKED_P0','formula':p0formula});return len(rows)-1
 if (a,b) in leaves:return call(*leaves[(a,b)])
 if a==b:return call('ops','gamma0Identity',(a,))
 s,t=local[a],local[b];assert s[0]==t[0]
 if s[0]=='I':
  p,q=prove(t[1],s[1]),prove(s[2],t[2])
  return mp(mp(call('ops','gamma0ImplicationCongruence',(s[1],t[1],s[2],t[2])),p),q)
 assert s[0]=='Q' and s[1]==t[1]
 p=prove(s[2],t[2]);g=gen(s[1],p)
 return mp(call('ops','distribution',(s[2],t[2],s[1])),g)
first=call('outer','c2WholePBothOuter17_20To24_25')
last=compose(first,prove(middle,target));output=lt('I',old,target)
assert rows[last]['formula']==output
pins={a:h for a,(_,h) in spec.items()};pins['p0']=P0PIN
cert={'format':'concrete-c2-whole-p-linked-v1','terms':local,'parent_pins':pins,'proof':rows,'endpoint':last,'output':output,
'definitions':{'OriginalP7415':old,'OuterAlignedOldP24_25':middle,'ActualP11490':target,'old_guard_fields':oldparts,'actual_guard_fields':newparts},
'source_pins':{'whole_witness':WPIN,'full_x0':XPIN},'p0_checker_source_sha256':p0gen,
'meaning':'Exact actual whole-witness P7415 implies literal canonical C2 P11490, using paid outer alpha, four contravariant guards, and the actual eleven-clause P0 implication. Finite linked native proof only; not U, X0, kernel, or a generic P scope schema.'}
def check(c):
 assert c['terms']==local and c['parent_pins']==pins and c['definitions']==cert['definitions'] and c['source_pins']==cert['source_pins']
 assert c['p0_checker_source_sha256']==p0gen
 done=[];nimp=0
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':f=call_formula(r['parent'],r['export'],r['args'])
  elif r['rule']=='IMPORT_CHECKED_P0':f=p0formula;nimp+=1
  elif r['rule']=='GEN':
   x,p=r['args'];assert local[x][0]=='NUM' and 0<=p<j;f=lt('Q',x,done[p])
  else:
   assert r['rule']=='MP';p,q=r['args'];assert 0<=p<j and 0<=q<j
   t=local[done[p]];assert t[0]=='I' and t[1]==done[q];f=t[2]
  assert r['formula']==f;done.append(f)
 assert nimp==1 and c['endpoint']==len(done)-1 and done[-1]==c['output']==output
check(cert)
negative=[]
def bad(name,edit):
 c=copy.deepcopy(cert);edit(c)
 try:check(c)
 except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError('negative accepted '+name)
bad('invented P axiom',lambda c:c['proof'][0].__setitem__('rule','AXIOM'))
bad('forged P0 pin',lambda c:c['parent_pins'].__setitem__('p0','0'*64))
bad('reversed whole endpoint',lambda c:c.__setitem__('output',lt('I',target,old)))
bad('unpaid original used as middle',lambda c:c['definitions'].__setitem__('OuterAlignedOldP24_25',old))
bad('unproved U target',lambda c:c.__setitem__('output',lt('I',old,ci(xc,13199))))
wi=next(i for i,r in enumerate(rows) if r.get('parent')=='well')
bad('Well wrong variance',lambda c:c['proof'][wi].__setitem__('export','oldWell24Support25ToActual9788'))
si=next(i for i,r in enumerate(rows) if r.get('parent')=='subset')
bad('Subset false conclusion',lambda c:c['proof'][si].__setitem__('formula',lt('NUM',1)))
gi=next(i for i,r in enumerate(rows) if r['rule']=='GEN')
bad('GEN forward reference',lambda c:c['proof'][gi]['args'].__setitem__(1,len(rows)))
bad('GEN wrong label',lambda c:c['proof'][gi]['args'].__setitem__(0,lt('NUM',1)))
mi=next(i for i,r in enumerate(rows) if r['rule']=='MP')
bad('MP forward reference',lambda c:c['proof'][mi]['args'].__setitem__(0,len(rows)))
bad('MP final wrong premise',lambda c:c['proof'][-1]['args'].__setitem__(1,0))
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode()
assert len(raw)<3*2**20 and time.monotonic()-start<25
dest=Path(__file__).resolve().parent
out=dest/'native-c2-whole-p-linked-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'WHOLE_C2_P_LINKED_PRODUCER_PASS_PENDING_INDEPENDENT_REVIEW',
'certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'rows':len(rows),'terms':len(local),'seconds':time.monotonic()-start,
'guard_exact_matches':4,'native_parents_replayed':checks,'p0_and_all_clauses_replayed':True,'negative_controls':negative,
'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':cert['meaning']}
out=dest/'native-c2-whole-p-linked-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))

