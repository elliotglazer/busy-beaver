from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization');H=ROOT/'lanes/equality-seed/full-q-n-calculus';S=ROOT/'lanes/k-schema/viable-alternative';START=time.monotonic()
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
BP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';SP='a110cd1b355b244b546782b538c73897b923fa9c81852de72cb57d49fcb25268';OP='16c032a2b5fe38d1d627caa39dbeb861602fed982d94374b3422837931d65745'
base=load(S/'native-neighborhood-probe-change-certificate.json',BP);source=load(S/'native-c1-gamma2-app-certificate.json',SP);outer=load(H/'native-c1-gamma8-outer-member-certificate.json',OP)
assert source['templates'][:97]==base['templates']
terms=copy.deepcopy(base['terms']);ix={tuple(z):i for i,z in enumerate(terms)}
def term(k,*xs):
 key=(k,*xs)
 if key not in ix:assert len(terms)<50000;ix[key]=len(terms);terms.append(list(key))
 return ix[key]
@lru_cache(None)
def mapped(j):
 z=source['terms'][j]
 if z[0]=='NUM':return term('NUM',{37: 39, 38: 39, 39: 40, 40: 41, 41: 42, 42: 43, 43: 44}.get(z[1],z[1]))
 if z[0]=='VAR' and z[1]=='c1Gamma2App':return term('VAR','c1Gamma8InnerDiagonalApp',z[2])
 if z[0] in ('I','R','E','Q'):return term(z[0],mapped(z[1]),mapped(z[2]))
 return term(*z)
newnames=['c1Gamma8InnerDiagonalAppRowToCanonical','c1Gamma8CanonicalInnerDiagonalAppToRow'];added=[]
for old,new in zip(source['templates'][97:99],newnames):
 s=copy.deepcopy(old);s['name']=new;s['parameters']=[mapped(i) for i in s['parameters']];s['output']=mapped(s['output'])
 for kind in ('guards','disequalities'):s[kind]=[[mapped(a),mapped(b)] for a,b in s[kind]]
 for r in s['proof']:
  r['formula']=mapped(r['formula']);a=r['args'];k=r['rule']
  if k=='CALL':r['args']=[a[0],[mapped(v) for v in a[1]],a[2]]
  elif k=='MP':pass
  elif k=='GEN':r['args']=[mapped(a[0]),a[1]]
  elif k=='R8':r['args']=[*[mapped(v) for v in a[:4]],a[4]]
  else:r['args']=[mapped(v) for v in a]
 added.append(s)
row=added[0]['parameters'][0]
for s in added:
 assert s['parameters']==[row] and not s['guards'];var=[]
 for x,y in s['disequalities']:
  if row in (x,y):z=y if x==row else x;assert terms[z][0]=='NUM';var.append(terms[z][1])
  else:assert terms[x][0]==terms[y][0]=='NUM' and terms[x][1]!=terms[y][1]
 assert sorted(var)==[5,40]
def ci(c,j):
 memo={}
 def go(i):
  if i in memo:return memo[i]
  z=c['terms'][i]
  if z[0]=='NUM':r=term(*z)
  else:assert z[0] in ('I','R','Q');r=term(z[0],go(z[1]),go(z[2]))
  memo[i]=r;return r
 return go(j)
@lru_cache(None)
def inst(j,value):
 if j==row:return term('NUM',value)
 z=terms[j]
 if z[0] in ('NUM','VAR'):return j
 return term(z[0],inst(z[1],value),inst(z[2],value))
old=ci(outer,outer['definitions']['AlignedAppParameterA']);new=ci(outer,outer['definitions']['ActualAppParameterA'])
assert inst(added[0]['output'],31)==term('I',old,new) and inst(added[1]['output'],31)==term('I',new,old)
@lru_cache(None)
def fv(j):
 z=terms[j]
 if z[0]=='NUM':assert z[1]==1;return frozenset()
 if z[0]=='R':return frozenset(terms[v][1] for v in z[1:])
 if z[0]=='I':return fv(z[1])|fv(z[2])
 return fv(z[2])-{terms[z[1]][1]}
assert fv(old)==fv(new)=={1,31,39}
cert={**copy.deepcopy(base),'format':'native-c1-gamma8-inner-diagonal-app-v1','terms':terms,'templates':base['templates']+added,'roots':newnames,'parent_certificate_sha256':BP,'reconstructed_source_sha256':SP,'outer_source_sha256':OP,'source_clause_pair':[9047,6881],'reconstruction_numeric_map':{'37': 39, '38': 39, '39': 40, '40': 41, '41': 42, '42': 43, '43': 44},'members':[39, 39],'row_parameter':row,'instances':{'31':{'old':old,'actual':new}},'meaning':'Two new complete symbolic native App proofs at members39 twice, replaying every reconstructed row against unchanged97 parents. Guards row!=5,40. No variable-substitution inference, full Gamma8 or P/U claim.'}
reader=H/'review_native_r00_erasure.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='92919e8e1571540dcc260f45f77c9b74a5223fd472f72a2ea059bcb53d4b7b35';body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
ns={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),ns);replay=ns['ns']['replay']
assert not any(r['rule'] in ('SUBST','ALPHA','CODE_ALIAS_R00','HYP') for s in cert['templates'] for r in s['proof'])
done,_,_,_=replay(cert);negative=[]
def bad(label,edit):
 c=copy.deepcopy(cert);edit(c)
 try:replay(c)
 except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError('accepted '+label)
for i in (97,98):
 for value in (5,40):
  def drop(c,i=i,value=value):
   s=c['templates'][i];j=next(j for j,p in enumerate(s['disequalities']) if row in p and any(c['terms'][v]==['NUM',value] for v in p));s['disequalities'].pop(j)
  bad('missing variable guard '+str((i,value)),drop)
 bad('undeclared row '+str(i),lambda c,i=i:c['templates'][i].__setitem__('parameters',[]))
 bad('invented SUBST '+str(i),lambda c,i=i:c['templates'][i]['proof'][0].__setitem__('rule','SUBST'))
 def selfmp(c,i=i):
  j,r=next((j,r) for j,r in enumerate(c['templates'][i]['proof']) if r['rule']=='MP');r['args'][0]=j
 bad('self MP '+str(i),selfmp)
allowed=[]
for value in (0,1,31,33,38,39,100,4096,5,40):
 c=copy.deepcopy(cert);ts=c['terms'];idx={tuple(z):i for i,z in enumerate(ts)}
 def t(*xs):
  if xs not in idx:idx[xs]=len(ts);ts.append(list(xs))
  return idx[xs]
 @lru_cache(None)
 def sub(j):
  if j==row:return t('NUM',value)
  z=ts[j]
  if z[0] in ('NUM','VAR'):return j
  return t(z[0],sub(z[1]),sub(z[2]))
 for s in added:
  out=sub(s['output']);guards=[[sub(a),sub(b)] for a,b in s['disequalities']];guards=[g for g in guards if g[0]!=g[1]]
  c['templates'].append({'name':s['name']+'At'+str(value),'parameters':[],'guards':[],'disequalities':guards,'output':out,'proof':[{'rule':'CALL','args':[s['name'],[t('NUM',value)],[]],'formula':out}],'endpoint':0})
 try:replay(c)
 except (AssertionError,KeyError,IndexError,TypeError,ValueError):assert value in (5,40);negative.append('actual forbidden CALL '+str(value))
 else:assert value not in (5,40);allowed.append(value)
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and time.monotonic()-START<25
p=H/'native-c1-gamma8-inner-diagonal-app-certificate.json';assert not p.exists();p.write_bytes(raw)
report={'status':'C1_GAMMA8_INNER_DIAGONAL_NATIVE_RECONSTRUCTION_PASS_PENDING_REVIEW','utc':datetime.now(timezone.utc).isoformat(),'certificate_sha256':hashlib.sha256(raw).hexdigest(),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'bytes':len(raw),'templates':len(done),'rows':[len(s['proof']) for s in added],'guards':[len(s['disequalities']) for s in added],'terms':len(terms),'row_guards':[5,40],'actual_allowed_CALL_values':allowed,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':cert['meaning']}
p=H/'native-c1-gamma8-inner-diagonal-app-generation.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
