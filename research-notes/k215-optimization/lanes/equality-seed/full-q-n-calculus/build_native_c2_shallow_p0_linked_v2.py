from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,gc,hashlib,json,time
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
H=ROOT/'lanes/equality-seed/full-q-n-calculus';S=ROOT/'lanes/k-schema/viable-alternative'
start=time.monotonic()
spec=[
(0,'02a7e4ab73489bf4abcda04435da9ffd8fd7665e96e4481f4894de46ce3fb8a8','fb09b3ea22f6d8a8e8b73d6bbead08884bf5acba3b10b64e29b0ca1cbb293993'),
(1,'c4996ba51ca79c608c689dadca54a4ca7a2a46b31fa3965e1d9047a53b32a659','a7f33bed4da7795c6462c7f8688c7ef69f54fe99806949ec736615b19592d874'),
(2,'e3c80bd2fb6f664f6a5f3b5ebee377a7d355cb66331c22d83c9853f118f6f427','bb24a65af218c6ed1f2dbeab83b2378558245ecb8c0d83c4b2430bafaac780f6'),
(3,'3bd0f5ffee4cfcf64509bd108cceeb59454932712d8ef28dc93455d453b145ee','13a41a0ce77813b15e444d5e3121614e34864073dd839f9b5232c6e604cf5d70'),
(5,'833dfaa45c3be1d26847697a10a6c1b22727549949afb845c5885fa44c239ac7','3b3479b62d496c277258d19157f071986c900204a0199a33e486d35ab7bcc9e7'),
(6,'af1db79075bbb1db146031008bd41646246362cacbe07a56419d2426181116df','8b4ff2f143f333ef2afd5b3d0f43cdc86142dd36edddadf7b6149ba7dc442c6d'),
(7,'f8995000a4bf21363265a0a7a64e3139b20d08fded33a07ce0c34de4dceaa68d','a32db873b96579e1cc5d49272016f7423c0ca8b2f629d02fc022968ece942691'),
(8,'e635b27509d7a2a8882a7c966861f195953f66e6b522b43758c3215230edabcc','2c04a579f17f5e3e67e608cc537c778863f446578c3d1f73b75837331a7ee794'),
(9,'9d91e8004eb23fc02d98cc38467a3a4b1d6faa5d09d0c28324a761f5b418c613','9d02070dde3bbf16740542346a4109fef28ea91c49d534a262d52de620fe4084'),
(10,'bf03e17381df1a47626f8f2ba9074a9ca5ca5128abeec9f5312aef24145e4ca5','b98b8e3eb54724e583508863fcb0db0ebc84339718eb3b5d1e8e5243f7fec6e1')]
def load(p,sha):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==sha
 return json.loads(raw)
local=[];lix={}
def lt(k,*args):
 t=(k,*args)
 if t not in lix:
  assert len(local)<12000;lix[t]=len(local);local.append(list(t))
 return lix[t]
def ci(c,i,binding=None):
 binding=binding or {};memo={}
 def go(j):
  if j in binding:return binding[j]
  if j in memo:return memo[j]
  t=c['terms'][j]
  if t[0] in ('R','E','I','Q'):r=lt(t[0],go(t[1]),go(t[2]))
  else:assert t[0]=='NUM';r=lt(*t)
  memo[j]=r;return r
 return go(i)
checked_roots={};parent_pins={};checks=[]
for i,genpin,certpin in spec:
 p=H/('build_native_c2_gamma'+str(i)+'_linked'+('_v2' if i==6 else '')+'.py')
 assert hashlib.sha256(p.read_bytes()).hexdigest()==genpin
 # Replay the exact existing concrete checker and finite parents, stopping before any write.
 prefix=[]
 for st in ast.parse(p.read_text()).body:
  prefix.append(st)
  if isinstance(st,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='lraw' for t in st.targets):break
 else:raise AssertionError('bounded prefix end not found')
 e={'__file__':str(p)};exec(compile(ast.Module(body=prefix,type_ignores=[]),str(p),'exec'),e)
 c=load(H/('native-c2-gamma'+str(i)+'-linked-certificate.json'),certpin)
 assert hashlib.sha256(e['lraw']).hexdigest()==certpin
 e['check'](c)
 checked_roots[i]=ci(c,c['output'])
 parent_pins['gamma'+str(i)]={'certificate_sha256':certpin,'checker_source_sha256':genpin}
 checks.append({'gamma':i,'native_parents':len(e['certs']),'linked_rows':len(c['proof'])})
 del e,c;gc.collect()
 assert time.monotonic()-start<25
reader=H/'review_native_r00_erasure.py'
assert hashlib.sha256(reader.read_bytes()).hexdigest()=='92919e8e1571540dcc260f45f77c9b74a5223fd472f72a2ea059bcb53d4b7b35'
part=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 part.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=part,type_ignores=[]),str(reader),'exec'),env)
replay=env['ns']['replay']
g4pin='e85502ee6631cb6d93b8d66fa309fc9f5aa14d3eb1a489a9dfe1877522da5440'
g4=load(H/'native-actual-c2-p-gamma4-conversion-certificate.json',g4pin)
assert not any(r['rule']=='CODE_ALIAS_R00' for s in g4['templates'] for r in s['proof'])
replay(g4)
s=next(s for s in g4['templates'] if s['name']=='oldAlignedP0Gamma4ToActualC2P0Gamma4')
assert not s['parameters'] and not s['guards']
for a,b in s['disequalities']:
 x,y=g4['terms'][a],g4['terms'][b];assert x[0]==y[0]=='NUM' and x[1]!=y[1]
checked_roots[4]=ci(g4,s['output']);parent_pins['gamma4']={'certificate_sha256':g4pin,'export':s['name']}
checks.append({'gamma':4,'native_templates':len(g4['templates'])})
OPIN='6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a'
ops=load(H/'native-gamma0-congruence-operations-certificate.json',OPIN);replay(ops)
parent_pins['ops']={'certificate_sha256':OPIN}
schemas={s['name']:s for s in ops['templates']}
def call_formula(name,args):
 s=schemas[name];assert len(s['parameters'])==len(args) and not s['guards']
 bind=dict(zip(s['parameters'],args))
 for a,b in s['disequalities']:
  x,y=local[ci(ops,a,bind)],local[ci(ops,b,bind)]
  assert x[0]==y[0]=='NUM' and x[1]!=y[1]
 return ci(ops,s['output'],bind)
XPIN='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
WPIN='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
xc=load(S/'x0-full-definition-block-v1.json',XPIN);wc=load(S/'native-c2-whole-witness-coordinate-certificate.json',WPIN)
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
def ast_local(a):
 if a[0]=='F':return lt('NUM',1)
 if a[0]=='R':return lt('R',lt('NUM',a[1]),lt('NUM',a[2]))
 if a[0]=='I':return lt('I',ast_local(a[1]),ast_local(a[2]))
 assert a[0]=='Q';return lt('Q',lt('NUM',a[1]),ast_local(a[2]))
F=lt('NUM',1)
def split11(i):
 out=[];rests=[i]
 for _ in range(10):
  t=local[i];assert t[0]=='I' and t[2]==F
  t=local[t[1]];assert t[0]=='I';a,n=t[1:]
  t=local[n];assert t[0]=='I' and t[2]==F
  out.append(a);i=t[1];rests.append(i)
 return out+[i],rests
common=subst(source_ast(wc,7385),17,24)
assert common==subst(common,20,25) and fv(common)=={1,24}
old=ast_local(common);target=ci(xc,11484)
olds,oldrests=split11(old);news,newrests=split11(target)
for i in range(11):assert local[checked_roots[i]]==['I',olds[i],news[i]],i
assert local[olds[10]][0]=='Q' and local[local[olds[10]][1]]==['NUM',101]
rows=[]
def leaf(i):
 rows.append({'rule':'IMPORT_CHECKED_GAMMA','index':i,'formula':checked_roots[i]});return len(rows)-1
def call(name,args):
 rows.append({'rule':'CALL','parent':'ops','export':name,'args':list(args),'formula':call_formula(name,args)});return len(rows)-1
def mp(p,q):
 t=local[rows[p]['formula']];assert t[0]=='I' and t[1]==rows[q]['formula']
 rows.append({'rule':'MP','args':[p,q],'formula':t[2]});return len(rows)-1
def imap(a,ap,b,bp,p,q):
 return mp(mp(call('gamma0ImplicationCongruence',(a,ap,b,bp)),p),q)
def conjunction(a,b):return lt('I',lt('I',a,lt('I',b,F)),F)
idF=call('gamma0Identity',(F,))
proofs=[leaf(i) for i in range(11)]
last=proofs[10];steps=[]
for i in reversed(range(10)):
 p,q=proofs[i],last
 a,ap=olds[i],news[i];b,bp=oldrests[i+1],newrests[i+1]
 # B -> B' gives not B' -> not B.
 nq=imap(bp,b,F,F,q,idF)
 # A -> A' gives (A' -> not B') -> (A -> not B).
 mid=imap(ap,a,lt('I',bp,F),lt('I',b,F),p,nq)
 # Contrapose this middle implication with the same concrete adapter.
 last=imap(lt('I',a,lt('I',b,F)),lt('I',ap,lt('I',bp,F)),F,F,mid,idF)
 assert rows[last]['formula']==lt('I',oldrests[i],newrests[i])
 steps.append({'index':i,'row':last,'old_conjunction':oldrests[i],'actual_conjunction':newrests[i]})
output=lt('I',old,target);assert rows[last]['formula']==output
cert={'format':'concrete-shallow-p0-eleven-conjunct-linked-v1','terms':local,'parent_pins':parent_pins,'proof':rows,'endpoint':last,'output':output,
'definitions':{'OldCaptureSafeP0':old,'ActualP0':target,'old_clauses':olds,'actual_clauses':news},
'conjunction_steps':steps,'source_pins':{'whole_witness':WPIN,'full_x0':XPIN},'source_terms':{'old_p':7415,'old_p0':7385,'actual_p':11490,'actual_p0':11484},
'meaning':'The exact capture-safe S(whole old P0_7385,17,24) implies literal P0_11484. Ten conjunction implications consume eleven actual finite child derivations. IMPORT_CHECKED_GAMMA is a link to those replayed derivations, not an axiom or native calculus rule. Outer-P alpha and guards remain separate.',
'approval_scope':'Producer replay complete. Gamma10 independent acceptance and this assembly review are pending.'}
def check(c):
 assert c['terms']==local and c['parent_pins']==parent_pins
 assert c['definitions']==cert['definitions'] and c['source_pins']==cert['source_pins'] and c['source_terms']==cert['source_terms']
 assert c['conjunction_steps']==steps
 done=[];imports=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='IMPORT_CHECKED_GAMMA':
   i=r['index'];assert type(i) is int and 0<=i<11;f=checked_roots[i];imports.append(i)
  elif r['rule']=='CALL':
   assert r['parent']=='ops';f=call_formula(r['export'],r['args'])
  else:
   assert r['rule']=='MP';p,q=r['args'];assert 0<=p<j and 0<=q<j
   t=local[done[p]];assert t[0]=='I' and t[1]==done[q];f=t[2]
  assert f==r['formula'];done.append(f)
 assert imports==list(range(11))
 assert c['endpoint']==len(done)-1 and done[-1]==c['output']==output
check(cert)
negative=[]
def bad(name,edit):
 c=copy.deepcopy(cert);edit(c)
 try:check(c)
 except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError('negative accepted '+name)
bad('unverified child index',lambda c:c['proof'][1].__setitem__('index',11))
bad('Gamma10 replaced with Gamma9',lambda c:c['proof'][11].__setitem__('index',9))
bad('invented native axiom',lambda c:c['proof'][1].__setitem__('rule','AXIOM'))
bad('forged Gamma10 hash',lambda c:c['parent_pins']['gamma10'].__setitem__('certificate_sha256','0'*64))
bad('missing conjunct10 import',lambda c:c['proof'].pop(11))
bad('wrong source P0',lambda c:c['source_terms'].__setitem__('old_p0',7355))
bad('wrong target P',lambda c:c['source_terms'].__setitem__('actual_p0',11490))
bad('whole P claimed',lambda c:c.__setitem__('output',lt('I',ci(wc,7415),ci(xc,11490))))
bad('capturing raw input substituted',lambda c:c.__setitem__('output',lt('I',ci(wc,7385),target)))
bad('different final conjunction',lambda c:c.__setitem__('output',lt('I',old,news[0])))
mi=next(i for i,r in enumerate(rows) if r['rule']=='MP')
bad('MP forward reference',lambda c:c['proof'][mi]['args'].__setitem__(0,len(rows)))
bad('final MP wrong premise',lambda c:c['proof'][-1]['args'].__setitem__(1,1))
bad('conjunction order changed',lambda c:c['conjunction_steps'].reverse())
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode()
assert len(raw)<3*2**20 and time.monotonic()-start<25
dest=Path(__file__).resolve().parent
out=dest/'native-c2-shallow-p0-linked-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'EXACT_SHALLOW_P0_PRODUCER_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW',
'certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(local),'rows':len(rows),'conjunction_maps':10,'actual_parent_checks':checks,'negative_controls':negative,
'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':cert['meaning']}
out=dest/'native-c2-shallow-p0-linked-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))

