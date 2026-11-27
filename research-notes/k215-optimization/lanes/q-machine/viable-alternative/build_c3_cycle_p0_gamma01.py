"""Fixed two-clause C3 cycle reconstruction. No generic renaming proof rule."""
from pathlib import Path
from functools import lru_cache
from collections import defaultdict,Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
OWN=Path(__file__).resolve().parent;W=OWN.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
PP='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';AP='c7c6d53bded9484ab0ae9fbe4643bf8812906551eaba60790662ddb55d467953'
def load(p,pin):
 b=p.read_bytes();assert len(b)<=3*1048576 and hashlib.sha256(b).hexdigest()==pin;return json.loads(b)
base=load(M/'native-r-only-library-q218.json',PP);X=load(K/'x0-full-definition-block-v1.json',XP);A=load(OWN/'native-c3-cycle-p-outer-certificate.json',AP)
SPECS={
 'outer0':(E/'native-c2-gamma0-outer-alpha-certificate.json','e5e0045fbab70e715dec771cb6f9c11e5865ee695d8cae7d46d1e56c7b5e0330'),
 'filter0':(E/'native-c2-gamma0-filter-core-certificate.json','83ffb03c6cda12a5d2b651518a6fb2c3b9ea0ddd176e22db99012baa5c60264d'),
 'outer1':(E/'native-c2-gamma1-outer-alpha-certificate.json','023df11ce54038204a2ffabd8ffabf712e31cfbc7305429224f24a0a59baf555'),
 'filter1':(E/'native-c2-gamma1-filter-core-v2-certificate.json','355de96ca0ff6cabd5b9704e964948f2e59894e04ac508f3d8b59b0bfe31c753'),
 'well_param':(E/'native-c2-shared-well26support27-v2-certificate.json','1bc77186dd6c655491d1b33eb90f9d4b963809fbbcfef419d21a8a2117f60597'),
 'well_output':(E/'native-c2-gamma0-output-well-certificate.json','ef43807b65295cf67e65130609649a3f70fb3e06dc7a960292235e5272ff0963'),
 'domains':(OWN/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
 'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
LINKS=[(E/'native-c2-gamma0-linked-certificate.json','fb09b3ea22f6d8a8e8b73d6bbead08884bf5acba3b10b64e29b0ca1cbb293993'),(E/'native-c2-gamma1-linked-certificate.json','a7f33bed4da7795c6462c7f8688c7ef69f54fe99806949ec736615b19592d874')]
oldlibs={key:load(*s)for key,s in SPECS.items()};oldlinks=[load(*s)for s in LINKS]
cycle={v:v+1 for v in range(22,64)};cycle[64]=22;assert set(cycle)==set(cycle.values())
MODES={'I':('F','F'),'Q':('L','F'),'R':('L','L'),'E':('L','L')}
# Every transformed formal has a unique syntactic role in its actual endpoint.
def engine(c,initial):
 ot=c['terms'];terms=copy.deepcopy(initial);ix={tuple(t):i for i,t in enumerate(terms)}
 def put(t):
  t=tuple(t)
  if t not in ix:assert len(terms)<50000;ix[t]=len(terms);terms.append(list(t))
  return ix[t]
 @lru_cache(None)
 def refs(j,mode):
  assert time.monotonic()-START<25;a=ot[j]
  if a[0]=='VAR':return frozenset({(j,mode)})
  if a[0]=='NUM':assert mode=='L'or a[1]==1;return frozenset()
  assert mode=='F'and a[0]in MODES
  m,n=MODES[a[0]];return refs(a[1],m)|refs(a[2],n)
 @lru_cache(None)
 def mapped(j,mode):
  refs(j,mode);a=ot[j]
  if a[0]=='VAR':return put(a)
  if a[0]=='NUM':return put(('NUM',cycle.get(a[1],a[1])if mode=='L'else a[1]))
  m,n=MODES[a[0]];return put((a[0],mapped(a[1],m),mapped(a[2],n)))
 roles={}
 def parameter_roles(s):
  name=s['name']
  if name not in roles:
   found=defaultdict(set)
   for v,r in refs(s['output'],'F'):found[v].add(r)
   assert set(found)==set(s['parameters'])and all(len(v)==1 for v in found.values()),name
   roles[name]=[next(iter(found[v]))for v in s['parameters']]
  return roles[name]
 return terms,put,mapped,parameter_roles
# Native rule roles here are explicit. Structural references are never renamed.
RULEMODES={'H1':['L','F'],'H2':['L','L','F'],'H3':['L','L','L'],'H4':['L','L','L'],'H5':['L','L'],'H6':['L','F','F'],'SYM':['L','L']}
newlibs={};stats={}
for key,c in oldlibs.items():
 assert c['templates'][:95]==base['templates']and c['terms'][:len(base['terms'])]==base['terms']
 if key=='ops':newlibs[key]=c;continue
 terms,put,mp,roles=engine(c,base['terms']);schemas={t['name']:t for t in c['templates']};templates=copy.deepcopy(base['templates']);counts=Counter();guards=0
 for old in c['templates'][95:]:
  assert not old['guards'];sc=copy.deepcopy(old);sc['output']=mp(old['output'],'F')
  sc['parameters']=[mp(i,r)for i,r in zip(old['parameters'],roles(old))];sc['disequalities']=[[mp(j,'L')for j in pair]for pair in old['disequalities']];guards+=len(sc['disequalities'])
  for ro,r in zip(old['proof'],sc['proof']):
   rule=ro['rule'];args=ro['args'];counts[rule]+=1;r['formula']=mp(ro['formula'],'F')
   if rule=='CALL':r['args']=[args[0],[mp(j,m)for j,m in zip(args[1],roles(schemas[args[0]]))],copy.deepcopy(args[2])];assert len(args[1])==len(roles(schemas[args[0]]))
   elif rule=='GEN':r['args']=[mp(args[0],'L'),args[1]]
   elif rule=='MP':r['args']=copy.deepcopy(args)
   else:assert rule in RULEMODES and len(args)==len(RULEMODES[rule]);r['args']=[mp(j,m)for j,m in zip(args,RULEMODES[rule])]
  templates.append(sc)
 nc={'format':'finite-c3-cycle-gamma01-parent-v1','source_pin':c['source_pin'],'terms':terms,'templates':templates,'roots':c['roots'],'original_certificate_sha256':SPECS[key][1],'generic_q218_parent_sha256':PP,'label_cycle':[22,64,22],'meaning':'Actual finite native rows reconstructed in typed formula/label roles. Export names retain their source spelling, but all concrete label roles use the stated cycle; no global renaming rule.'}
 newlibs[key]=nc;stats[key]={'templates':len(templates),'terms':len(terms),'rows_reconstructed':sum(counts.values()),'disequalities_reconstructed':guards,'rule_counts':dict(counts)}
# Actual parent replay is mandatory once for every finite library.
RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';reader=M/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay'];verified={}
for key,c in newlibs.items():
 assert time.monotonic()-START<25;done,sz,dep,cnt=replay(c);assert not cnt.get('CODE_ALIAS_R00',0);verified[key]=done
# Both complete links are reconstructed, not treated as axiomatized imports.
newlinks=[]
for g,old in enumerate(oldlinks):
 terms,put,mp,unused=engine(old,[]);rows=[];alias={k:(k+str(g)if k in('outer','filter')else k)for k in old['parent_pins']}
 for k,pin in old['parent_pins'].items():assert pin==SPECS[alias[k]][1]
 role_engines={key:engine(oldlibs[key],[])[3]for key in alias.values()}
 for ro in old['proof']:
  r=copy.deepcopy(ro);rule=r['rule'];r['formula']=mp(ro['formula'],'F')
  if rule=='CALL':
   key=alias[ro['parent']];schema=next(t for t in oldlibs[key]['templates']if t['name']==ro['export']);rr=role_engines[key](schema);assert len(rr)==len(ro['args']);r['args']=[mp(j,m)for j,m in zip(ro['args'],rr)];r['parent']=key
  elif rule=='GEN':r['args']=[mp(ro['args'][0],'L'),ro['args'][1]]
  else:assert rule=='MP';r['args']=copy.deepcopy(ro['args'])
  rows.append(r)
 definitions={k:mp(j,'F')for k,j in old['definitions'].items()}
 newlinks.append({'terms':terms,'proof':rows,'endpoint':old['endpoint'],'output':mp(old['output'],'F'),'definitions':definitions,'conjunct_index':g,'original_link_sha256':LINKS[g][1]})
# One independent DAG pool for exact source comparison and linked-rule checking.
pool=[];ix={}
def put(t):
 t=tuple(t)
 if t not in ix:assert len(pool)<50000;ix[t]=len(pool);pool.append(t)
 return ix[t]
def ci(c,j,binding=None):
 binding=binding or{}
 @lru_cache(None)
 def go(i):
  if i in binding:return binding[i]
  t=c['terms'][i]
  if t[0]=='NUM':return put(t)
  assert t[0]in MODES;return put((t[0],go(t[1]),go(t[2])))
 return go(j)
N=lambda n:put(('NUM',n));F=N(1);I=lambda a,b:put(('I',a,b));Q=lambda n,b:put(('Q',N(n),b))
def im(j):assert pool[j][0]=='I';return pool[j][1:]
def both(j):a,z=im(j);assert z==F;a,b=im(a);b,z=im(b);assert z==F;return a,b
def ad(j,n):assert pool[j][0]=='Q'and pool[pool[j][1]]==('NUM',n);return im(pool[j][2])
def ex(j,n):q,z=im(j);assert z==F and pool[q][0]=='Q'and pool[pool[q][1]]==('NUM',n);b,z=im(pool[q][2]);assert z==F;return b
j=ci(X,X['roots']['X0Inverse_X17'])
for n,num in((19,0),(20,4),(21,0),(22,3)):
 _,j=ad(j,n)
 for _ in range(num):_,j=im(j)
bij,j=im(j);assert bij==ci(X,13761)and j==ci(X,14002);_,j=both(ex(j,23));_,j=both(ex(j,24));_,j=both(j);canonicalP,_=both(j);assert canonicalP==ci(X,5042)
_,j=ad(canonicalP,25);_,j=ad(j,26);_,j=im(j);_,canonicalP0=im(j);assert canonicalP0==ci(X,5036)
oldP0=ci(A,A['definitions']['CommonCaptureSafeP0']);j=ci(A,A['definitions']['OuterAlignedOldP24_25']);_,j=ad(j,25);_,j=ad(j,26);_,j=im(j);_,p0=im(j);assert p0==oldP0
def clauses(j):
 out=[]
 for _ in range(10):a,j=both(j);out.append(a)
 out.append(j);return out
oldcl=clauses(oldP0);newcl=clauses(canonicalP0)
@lru_cache(None)
def fv(j):
 a=pool[j]
 if a[0]=='NUM':assert a[1]==1;return frozenset()
 if a[0]in('R','E'):return frozenset(pool[v][1]for v in a[1:])
 if a[0]=='I':return fv(a[1])|fv(a[2])
 assert a[0]=='Q';return fv(a[2])-{pool[a[1]][1]}
def check_link(c,g):
 assert c['conjunct_index']==g and c['original_link_sha256']==LINKS[g][1]and c['endpoint']==89 and len(c['proof'])==90
 assert ci(c,c['definitions']['OldAlignedGamma'+str(g)])==oldcl[g]and ci(c,c['definitions']['ActualGamma'+str(g)])==newcl[g]
 assert ci(c,c['output'])==I(oldcl[g],newcl[g])and fv(oldcl[g])==fv(newcl[g])=={1,25}
 earlier=[]
 for k,r in enumerate(c['proof']):
  f=ci(c,r['formula']);rule=r['rule'];args=r.get('args',[])
  if rule=='CALL':
   key=r['parent'];sc=verified[key][r['export']];assert not sc['guards']and len(args)==len(sc['parameters']);bd=dict(zip(sc['parameters'],[ci(c,j)for j in args]))
   for a,b in sc['disequalities']:
    a,b=pool[ci(newlibs[key],a,bd)],pool[ci(newlibs[key],b,bd)];assert a[0]==b[0]=='NUM'and a[1]!=b[1]
   assert f==ci(newlibs[key],sc['output'],bd)
  elif rule=='MP':
   a,b=args;assert 0<=a<k and 0<=b<k;u,v=im(earlier[a]);assert u==earlier[b]and v==f
  elif rule=='GEN':
   a,b=args;assert 0<=b<k;label=pool[ci(c,a)];assert label[0]=='NUM'and label[1]>0;assert f==Q(label[1],earlier[b])
  else:raise AssertionError(('unproved rule',rule))
  earlier.append(f)
 assert earlier[c['endpoint']]==ci(c,c['output']);return dict(Counter(r['rule']for r in c['proof']))
linkstats=[check_link(c,g)for g,c in enumerate(newlinks)]
negative=[]
def reject_link(g,name,edit):
 assert time.monotonic()-START<25;c=copy.deepcopy(newlinks[g]);edit(c)
 try:check_link(c,g)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
 else:raise AssertionError(name)
for g in(0,1):
 reject_link(g,'wrong conjunct '+str(g),lambda c:c.__setitem__('conjunct_index',1-g))
 reject_link(g,'bare target '+str(g),lambda c,g=g:c.__setitem__('output',c['definitions']['ActualGamma'+str(g)]))
 reject_link(g,'wrong old source '+str(g),lambda c,g=g:c['definitions'].__setitem__('OldAlignedGamma'+str(g),c['definitions']['ActualGamma'+str(g)]))
 reject_link(g,'receipt import '+str(g),lambda c:c['proof'][0].__setitem__('export','review_pass'))
 reject_link(g,'open HYP '+str(g),lambda c:c['proof'][0].__setitem__('rule','HYP'))
 def badmp(c):k,r=next((k,r)for k,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=k
 reject_link(g,'forward MP '+str(g),badmp)
 def badgen(c):r=next(r for r in c['proof']if r['rule']=='GEN');r['args'][0]=next(i for i,a in enumerate(c['terms'])if a==['NUM',25])
 reject_link(g,'changed GEN '+str(g),badgen)
# A changed native guard must fail the actual reader, not just the link checker.
bad=copy.deepcopy(newlibs['filter0']);bad['templates'][-1]['disequalities'].pop()
try:replay(bad)
except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append('native missing filter guard')
else:raise AssertionError('missing guard accepted')
assert time.monotonic()-START<25
rawparents={};pins={};paths={}
# Source IDs are read directly, without expanding or rescanning the formula DAG.
xt=X['terms'];xf=next(i for i,t in enumerate(xt)if t==['NUM',1])
def rawboth(j):
 a,z=xt[j][1:];assert xt[j][0]=='I'and z==xf
 a,b=xt[a][1:];b,z=xt[b][1:];assert z==xf;return a,b
raw_clause0,j=rawboth(5036);raw_clause1,_=rawboth(j)
for key,c in newlibs.items():
 if key=='ops':pins[key]=SPECS[key][1];paths[key]=str(SPECS[key][0].relative_to(W)).replace('\\','/');continue
 raw=(json.dumps(c,separators=(',',':'))+'\n').encode();assert len(raw)<=3*1048576;rawparents[key]=raw;pins[key]=hashlib.sha256(raw).hexdigest();paths[key]='lanes/q-machine/viable-alternative/native-c3-cycle-gamma01-'+key+'-certificate.json';stats[key]['bytes']=len(raw);stats[key]['sha256']=pins[key]
packet={'format':'concrete-c3-cycle-gamma01-linked-v1','parent_pins':pins,'parent_paths':paths,'original_link_pins':[s[1]for s in LINKS],'source_X0_sha256':XP,'paid_outer_sha256':AP,'canonical_P':5042,'canonical_P0':5036,'old_common_P0':A['definitions']['CommonCaptureSafeP0'],'clauses':newlinks,'meaning':'Complete first two P0 clause conversions under the exact typed label cycle. Real reconstructed finite parents are required and replayed. No whole P0/P/U or general label substitution rule.'}
raw=(json.dumps(packet,separators=(',',':'))+'\n').encode();assert len(raw)<=3*1048576 and time.monotonic()-START<25
for key,b in rawparents.items():
 p=W/paths[key];assert not p.exists();p.write_bytes(b)
out=OWN/'native-c3-cycle-p0-gamma01-linked-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C3_CYCLE_P0_GAMMA01_NATIVE_LINKED_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'bytes':len(raw),'reconstructed_parents':stats,'unchanged_operations_parent':SPECS['ops'][1],'link_rows':[90,90],'link_rules':linkstats,'free_labels':[1,25],'source_ids':{'P':5042,'P0':5036,'old_common_P0':A['definitions']['CommonCaptureSafeP0']},'canonical_clauses':[raw_clause0,raw_clause1],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Two exact P0 clauses only. Parent names retain original spellings; finite proofs have actual cycled labels. No full P0/P/U/C3/kernel claim.'}
with(OWN/'c3-cycle-p0-gamma01-generation.json').open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps(report,indent=2))
