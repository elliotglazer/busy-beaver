from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
H=ROOT/'lanes/equality-seed/full-q-n-calculus';S=ROOT/'lanes/k-schema/viable-alternative'
start=time.monotonic()
def load(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
BP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
WP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
base=load(S/'native-neighborhood-probe-change-certificate.json',BP)
xc=load(S/'x0-full-definition-block-v1.json',XP);wc=load(S/'native-c2-whole-witness-coordinate-certificate.json',WP)
reader=H/'review_native_r00_erasure.py'
assert hashlib.sha256(reader.read_bytes()).hexdigest()=='92919e8e1571540dcc260f45f77c9b74a5223fd472f72a2ea059bcb53d4b7b35'
part=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 part.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=part,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
def parse(c,j):
 ts=c['terms'];memo={}
 def go(i):
  if i in memo:return memo[i]
  t=ts[i]
  if t==['NUM',1]:z=('F',)
  elif t[0]=='R':z=('R',ts[t[1]][1],ts[t[2]][1])
  elif t[0]=='I':z=('I',go(t[1]),go(t[2]))
  else:assert t[0]=='Q';z=('Q',ts[t[1]][1],go(t[2]))
  memo[i]=z;return z
 return go(j)
def subst(a,x,y):
 if a[0]=='F':return a
 if a[0]=='R':return ('R',*(y if n==x else n for n in a[1:]))
 if a[0]=='I':return ('I',subst(a[1],x,y),subst(a[2],x,y))
 assert a[0]=='Q'
 if a[1]==x:return a
 assert a[1]!=y
 return ('Q',a[1],subst(a[2],x,y))
def remake(which):
 if which in ('diag','edge'):
  pin='6a324cff301d9f8e5b3b0fcfba56d18e441a19b0521fe3ed9bed68c601d7c1ba'
  src=load(H/'native-c2-gamma0-shared-app-certificate.json',pin)
  oldnames=['gamma0AppRowToCanonical','gamma0CanonicalAppToRow']
  stem='gamma8InnerDiagonal' if which=='diag' else 'gamma8InnerEdge';newnames=[stem+'RowToCanonical',stem+'CanonicalToRow']
 else:
  pin='ef43807b65295cf67e65130609649a3f70fb3e06dc7a960292235e5272ff0963'
  src=load(H/'native-c2-gamma0-output-well-certificate.json',pin)
  oldnames=['oldWell28Support29ToActual10037'];newnames=['oldWell30Support31ToActual10861']
 assert src['templates'][:97]==base['templates']
 terms=copy.deepcopy(base['terms']);ix={tuple(t):i for i,t in enumerate(terms)}
 def term(k,*a):
  t=(k,*a)
  if t not in ix:
   assert len(terms)<50000;ix[t]=len(terms);terms.append(list(t))
  return ix[t]
 perm={30:34,31:34 if which=='diag' else 33,32:35,33:36,34:37,35:38,36:39}
 assert 0 not in perm and 1 not in perm
 @lru_cache(None)
 def mt(j):
  t=src['terms'][j]
  if t[0]=='NUM':return term('NUM',perm.get(t[1],t[1]))
  if t[0]=='VAR' and t[1]=='gamma0App':return term('VAR','gamma8Inner'+which,t[2])
  if t[0] in ('I','Q','R','E'):return term(t[0],mt(t[1]),mt(t[2]))
  return term(*t)
 added=[]
 for on,nn in zip(oldnames,newnames):
  sc=copy.deepcopy(next(s for s in src['templates'] if s['name']==on));sc['name']=nn
  sc['parameters']=[mt(i) for i in sc['parameters']];sc['output']=mt(sc['output'])
  for k in ('guards','disequalities'):sc[k]=[[mt(a),mt(b)] for a,b in sc[k]]
  for r in sc['proof']:
   r['formula']=mt(r['formula']);a=r['args'];k=r['rule']
   if k=='CALL':r['args']=[a[0],[mt(i) for i in a[1]],a[2]]
   elif k=='MP':pass
   elif k=='GEN':r['args']=[mt(a[0]),a[1]]
   elif k=='R8':r['args']=[*[mt(i) for i in a[:4]],a[4]]
   else:r['args']=[mt(i) for i in a]
  added.append(sc)
 def enc(a):
  if a[0]=='F':return term('NUM',1)
  if a[0]=='R':return term('R',term('NUM',a[1]),term('NUM',a[2]))
  if a[0]=='I':return term('I',enc(a[1]),enc(a[2]))
  return term('Q',term('NUM',a[1]),enc(a[2]))
 instances={};defs={}
 if which in ('diag','edge'):
  row=added[0]['parameters'][0]
  assert {next(terms[j][1] for j in p if terms[j][0]=='NUM') for p in added[0]['disequalities'] if row in p}=={5,35}
  @lru_cache(None)
  def inst(j,n):
   if j==row:return term('NUM',n)
   t=terms[j]
   if t[0] in ('I','Q','R','E'):return term(t[0],inst(t[1],n),inst(t[2],n))
   return j
  for value,oldid,oldrow,newid in ([(26,7078,12,11208)] if which=='diag' else [(28,7112,3,11243)]):
   old=subst(subst(subst(parse(wc,oldid),oldrow,value),30,34),7,33)
   new=parse(xc,newid);a,b=enc(old),enc(new)
   assert inst(added[0]['output'],value)==term('I',a,b)
   assert inst(added[1]['output'],value)==term('I',b,a)
   instances[str(value)]={'old':a,'actual':b,'old_clause_app_term':oldid,'actual_clause_app_term':newid}
  defs={'members':[34,34 if which=='diag' else 33],'row_parameter':row}
 else:
  old=subst(subst(parse(wc,6563),22,30),23,31);new=parse(xc,10861);a,b=enc(old),enc(new)
  assert added[0]['output']==term('I',a,b)
  defs={'OldWell30Support31':a,'ActualWell10861':b}
 cert={**copy.deepcopy(base),'format':'native-c2-gamma8-reconstructed-'+which+'-v1','terms':terms,'templates':base['templates']+added,'roots':newnames,'parent_certificate_sha256':BP,'reconstructed_source_sha256':pin,'reconstruction_numeric_map':perm,'full_x0_sha256':XP,'whole_witness_sha256':WP,'instances':instances,'definitions':defs,'meaning':'New concrete native proof reconstructed from exact prior rows, with every rule and guard replayed. No substitution inference is added. Gamma8 inner '+which+' App leaf only; no full Gamma8/P/U claim.'}
 def check(c):
  assert c['templates'][:97]==base['templates'] and c['terms'][:len(base['terms'])]==base['terms']
  assert c['roots']==newnames and c['definitions']==defs and c['instances']==instances
  for i,s in enumerate(added):assert c['templates'][97+i]['output']==s['output'] and c['templates'][97+i]['parameters']==s['parameters']
  assert not any(r['rule']=='CODE_ALIAS_R00' for s in c['templates'] for r in s['proof'])
  return replay(c)
 done,sizes,depths,counts=check(cert)
 neg=[]
 def bad(name,edit):
  c=copy.deepcopy(cert);edit(c)
  try:check(c)
  except (AssertionError,KeyError,IndexError,TypeError,ValueError):neg.append(name)
  else:raise AssertionError('negative accepted '+name)
 bad('false endpoint',lambda c:c['templates'][-1].__setitem__('output',term('NUM',1)))
 bad('invented axiom',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','AXIOM'))
 bad('first guard removed',lambda c:c['templates'][97]['disequalities'].pop(0))
 bad('last guard removed',lambda c:c['templates'][97]['disequalities'].pop())
 mi=next(i for i,r in enumerate(added[0]['proof']) if r['rule']=='MP')
 gi=next(i for i,r in enumerate(added[0]['proof']) if r['rule']=='GEN')
 bad('MP forward dependency',lambda c:c['templates'][97]['proof'][mi]['args'].__setitem__(0,10**6))
 bad('GEN missing dependency',lambda c:c['templates'][97]['proof'][gi]['args'].__setitem__(1,10**6))
 bad('changed parent',lambda c:c['templates'][0].__setitem__('output',term('NUM',1)))
 if which in ('diag','edge'):
  for value in (5,35):
   gi=next(i for i,pair in enumerate(added[0]['disequalities']) if row in pair and any(terms[j]==['NUM',value] for j in pair))
   bad('delete row!='+str(value),lambda c,i=gi:c['templates'][97]['disequalities'].pop(i))
  bad('wrong source App',lambda c:c['instances'][str(26 if which=='diag' else 28)].__setitem__('actual_clause_app_term',10080))
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode()
 assert len(raw)<3*2**20 and time.monotonic()-start<25
 path=H/('native-c2-gamma8-'+('inner-'+which+'-app')+'-certificate.json');assert not path.exists();path.write_bytes(raw)
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'NATIVE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(cert['templates']),'terms':len(terms),'negative_controls':neg,'rows':[len(s['proof']) for s in added],'guards':[len(s['disequalities']) for s in added],'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':cert['meaning']}
 out=path.with_name(path.name.replace('certificate','generation'));assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps(report))
remake('diag');remake('edge')

