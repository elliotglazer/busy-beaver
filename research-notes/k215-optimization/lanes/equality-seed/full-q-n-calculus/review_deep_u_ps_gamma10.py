from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,json,hashlib,copy,time
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
H=ROOT/'lanes/equality-seed/full-q-n-calculus';M=ROOT/'lanes/logical-basis/bb195-metatheory';Q=ROOT/'lanes/q-machine/viable-alternative';S=ROOT/'lanes/k-schema/viable-alternative'
start=time.monotonic()
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==pin
 return json.loads(raw)
XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';WP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
xc=load(S/'x0-full-definition-block-v1.json',XP);wc=load(S/'native-c2-whole-witness-coordinate-certificate.json',WP)
spec={
'outer':(M/'native-u-ps-gamma10-outer-certificate.json','9862acf76bdf676e250f7761bd8914f42a5088b4381e7b0315db3ed7a107c03a'),
'filter':(M/'native-u-ps-gamma10-filter-certificate.json','79b56ff38504c0abeb612ac036255aaf0decb113bd79be92f971d0bc2becad92'),
'app':(M/'native-u-ps-gamma8-app-certificate.json','bc99caf62ab30c9f0c0f45ed7eed14cc7600c3c1019342adf88f3d261cc7cb6d'),
'edge':(Q/'native-u-ps-gamma9-edge-certificate.json','712a78ba33f327d325ef0dcc1e99dfb1a596d7af815ff3166a5c2cbb0f1ac46b'),
'well_output':(M/'native-u-ps-gamma8-well-certificate.json','15f9220440bb25a63bab2848a8e8759202ece59d9c9248b55f3e447ab8ab2788'),
'wellA':(H/'native-c2-gamma0-output-well-certificate.json','ef43807b65295cf67e65130609649a3f70fb3e06dc7a960292235e5272ff0963'),
'wellB':(H/'native-c2-gamma2-output-well-certificate.json','6791463a9b0e6bf4d8bfa9c9b595ef95931ba7808e4ce8c978c443aea1fee6c7'),
'domains':(Q/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
'ops':(H/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
cs={k:load(*v) for k,v in spec.items()}
LP='402728cc2f1f1d7d2c081a587c9d63806b263f602ac130339b7e0c44586ce93c'
link=load(M/'native-u-ps-gamma10-reverse-linked-certificate.json',LP)
base=load(S/'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c')
reader=H/'review_native_r00_erasure.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='92919e8e1571540dcc260f45f77c9b74a5223fd472f72a2ea059bcb53d4b7b35'
prefix=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 prefix.append(st)
ns={'__file__':str(reader)};exec(compile(ast.Module(body=prefix,type_ignores=[]),str(reader),'exec'),ns);replay=ns['ns']['replay']
for k,c in cs.items():
 assert not any(r['rule']=='CODE_ALIAS_R00' for s in c['templates'] for r in s['proof'])
 replay(c)
 if k in ('outer','filter'):
  assert c['templates'][:97]==base['templates'] and c['terms'][:len(base['terms'])]==base['terms']
  assert len(c['templates'])==98
  assert c['actual_PS_P0']==[12236,12230] and c['source_Gamma10_terms']==[7355,12200]
# Independent R-only syntax and capture-safe substitution.
F=('F',)
def parse(c,j):
 ts=c['terms']
 @lru_cache(None)
 def go(i):
  t=ts[i]
  if t==['NUM',1]:return F
  if t[0]=='R':
   assert ts[t[1]][0]==ts[t[2]][0]=='NUM';return ('R',ts[t[1]][1],ts[t[2]][1])
  if t[0]=='I':return ('I',go(t[1]),go(t[2]))
  assert t[0]=='Q' and ts[t[1]][0]=='NUM';return ('Q',ts[t[1]][1],go(t[2]))
 return go(j)
@lru_cache(None)
def fv(a):
 if a==F:return frozenset()
 if a[0]=='R':return frozenset(a[1:])
 if a[0]=='I':return fv(a[1])|fv(a[2])
 return fv(a[2])-{a[1]}
@lru_cache(None)
def labs(a):
 if a==F:return frozenset()
 if a[0]=='R':return frozenset(a[1:])
 if a[0]=='I':return labs(a[1])|labs(a[2])
 return labs(a[2])|{a[1]}
@lru_cache(None)
def sub(a,x,y):
 if x==y or x not in fv(a):return a
 if a[0]=='R':return ('R',*(y if n==x else n for n in a[1:]))
 if a[0]=='I':return ('I',sub(a[1],x,y),sub(a[2],x,y))
 assert a[0]=='Q';v,b=a[1:]
 assert v!=x
 if v==y:
  n=max(labs(b)|{x,y})+1;b=sub(b,v,n);v=n
 return ('Q',v,sub(b,x,y))
def both(a):
 assert a[0]=='I' and a[2]==F and a[1][0]=='I'
 x,nb=a[1][1:];assert nb[0]=='I' and nb[2]==F;return x,nb[1]
def split(a):
 out=[]
 for _ in range(10):x,a=both(a);out.append(x)
 return out+[a]
def allD(a,v):
 assert a[:2]==('Q',v) and a[2][0]=='I';return a[2][1:]
def exD(a,v):
 assert a[0]=='I' and a[2]==F and a[1][:2]==('Q',v)
 b=a[1][2];assert b[0]=='I' and b[2]==F;return both(b[1])
def fields(a,vs):
 ar,asu,br,bsu,tr,tsu,x,y,z=vs
 da,a=allD(a,ar);dsa,a=allD(a,asu);assert a[0]=='I';wa,a=a[1:]
 db,a=allD(a,br);dsb,a=allD(a,bsu);assert a[0]=='I';wb,a=a[1:]
 dt,a=exD(a,tr);dst,a=exD(a,tsu);wt,fil=both(a)
 dx,a=allD(fil,x);dy,matrix=allD(a,y)
 fw,bw=both(matrix);assert fw[0]==bw[0]=='I'
 at,rhs=fw[1:];assert bw[1:]==(rhs,at)
 r,tail=both(rhs);nb,inner=both(tail);dz,edges=exD(inner,z);ea,eb=both(edges)
 return dict(WellA=wa,WellB=wb,WellT=wt,Filter=fil,AppT=at,AppR=r,Nb=nb,Inner=inner,InnerD=dz,EdgeA=ea,EdgeB=eb,domains=(da,dsa,db,dsb,dt,dst,dx,dy,dz))
# Recover actual PS from U, and its P0 from its complete P formula.
u=parse(xc,13199)
_,u=allD(u,24);_,u=allD(u,25);assert u[0]=='I';u=u[2];assert u[0]=='I'
assert u[1]==parse(xc,12236)
ps=u[1];_,ps=allD(ps,26);_,ps=allD(ps,27);assert ps[0]=='I';ps=ps[2];assert ps[0]=='I';np0=ps[2]
assert np0==parse(xc,12230)
op=parse(wc,7436);_,op=allD(op,17);_,op=allD(op,20);op=op[2];op0=op[2];assert op0==parse(wc,7385)
old=split(sub(op0,17,26))[10];new=split(np0)[10]
assert old==sub(parse(wc,7355),17,26) and new==parse(xc,12200)
assert fv(old)==fv(new)=={1,26}
po=fields(old,(24,25,101,27,22,23,6,7,30));pn=fields(new,(28,29,30,31,32,33,34,35,36))
# Each listed old/new field is read from full source, not definitions metadata.
raw=fields(parse(wc,7355),(24,25,26,27,22,23,6,7,30))
for k,oi,ni in [('WellA',7267,10037),('WellB',7290,10861),('WellT',6563,11618),('Filter',7330,12175),('AppT',6569,11661),('AppR',6579,11670),('Nb',6771,11945),('Inner',7315,12160),('InnerD',7019,3089),('EdgeA',7298,12152),('EdgeB',7306,12095)]:
 assert raw[k]==parse(wc,oi) and pn[k]==parse(xc,ni)
# Independently rename the unique selected bound formulas; substitution pays
# private capture repair in each new body. This only specifies endpoints.
def rename_unique(a,x,y):
 visited=set();changed=[]
 @lru_cache(None)
 def walk(b):
  if b==F or b[0]=='R':return b
  if b[0]=='I':return ('I',walk(b[1]),walk(b[2]))
  if b[1]==x:
   assert y not in fv(b[2])-{x};changed.append(b)
   return ('Q',y,sub(b[2],x,y))
  return ('Q',b[1],walk(b[2]))
 out=walk(a);assert len(changed)==1,(x,y,len(changed));return out
middle=old
for x,y in ((24,28),(25,29),(101,30),(27,31),(22,32),(23,33)):
 middle=rename_unique(middle,x,y)
pm=fields(middle,(28,29,30,31,32,33,6,7,102))
partial=pm['Filter']
for x,y in ((6,34),(7,35),(102,36)):partial=rename_unique(partial,x,y)
# Make the full member-aligned formula to inspect exact edge free coordinates.
@lru_cache(None)
def replace_filter(a):
 if a==pm['Filter']:return partial
 if a==F or a[0]=='R':return a
 if a[0]=='I':return ('I',replace_filter(a[1]),replace_filter(a[2]))
 return ('Q',a[1],replace_filter(a[2]))
pp=fields(replace_filter(middle),(28,29,30,31,32,33,34,35,36))
assert fv(pp['EdgeA'])==fv(pn['EdgeA'])=={1,28,34,36}
assert fv(pp['EdgeB'])==fv(pn['EdgeB'])=={1,30,34,36}
assert fv(middle)==fv(old)=={1,26}
assert parse(cs['outer'],cs['outer']['definitions']['OriginalOldGamma10At26'])==old
assert parse(cs['outer'],cs['outer']['definitions']['OuterAlignedOldGamma10'])==middle
assert parse(cs['filter'],cs['filter']['definitions']['OuterAlignedOldGamma10Filter'])==pm['Filter']
assert parse(cs['filter'],cs['filter']['definitions']['MembersInnerAlignedOldGamma10Filter'])==partial
for a,left,right in [('outer',middle,old),('filter',partial,pm['Filter'])]:
 assert parse(cs[a],cs[a]['templates'][-1]['output'])==('I',left,right)
# Independent canonical term import and linked rule reader.
pool=[];ix={}
def term(k,*xs):
 z=(k,*xs)
 if z not in ix:assert len(pool)<15000;ix[z]=len(pool);pool.append(list(z))
 return ix[z]
def imp(c,j,bind=None):
 bind=bind or {};memo={}
 def go(i):
  if i in bind:return bind[i]
  if i in memo:return memo[i]
  t=c['terms'][i]
  if t[0]=='NUM':z=term(*t)
  else:assert t[0] in ('R','E','I','Q');z=term(t[0],go(t[1]),go(t[2]))
  memo[i]=z;return z
 return go(j)
def form(a):
 if a==F:return term('NUM',1)
 if a[0]=='R':return term('R',term('NUM',a[1]),term('NUM',a[2]))
 if a[0]=='I':return term('I',form(a[1]),form(a[2]))
 return term('Q',term('NUM',a[1]),form(a[2]))
schemas={a:{s['name']:s for s in c['templates']} for a,c in cs.items()}
def native(a,name,args):
 s=schemas[a][name];assert len(args)==len(s['parameters']) and not s['guards']
 bd=dict(zip(s['parameters'],args))
 for x,y in s['disequalities']:
  u,v=pool[imp(cs[a],x,bd)],pool[imp(cs[a],y,bd)]
  assert u[0]==v[0]=='NUM' and u[1]!=v[1]
 return imp(cs[a],s['output'],bd)
for r,k in ((28,'EdgeA'),(30,'EdgeB')):
 args=[term('NUM',r)]
 assert native('edge','uPSGamma9EdgeOldToActual',args)==term('I',form(pp[k]),form(pn[k]))
 assert native('edge','uPSGamma9EdgeActualToOld',args)==term('I',form(pn[k]),form(pp[k]))
expecteddefs={'ActualGamma10':new,'OuterAlignedOldGamma10':middle,'OriginalOldGamma10At26':old,'OuterAlignedOldGamma10Filter':pm['Filter'],'MembersInnerAlignedOldGamma10Filter':partial,'ActualGamma10Filter':pn['Filter']}
def check(c):
 assert c['parent_pins']=={a:v[1] for a,v in spec.items()}
 assert c['actual_PS_P0_Gamma10']==[12236,12230,12200] and c['old_P_P0_Gamma10']==[7436,7385,7355]
 for k,a in expecteddefs.items():assert imp(c,c['definitions'][k])==form(a)
 for j,t in enumerate(c['terms']):
  assert (t[0]=='NUM' and len(t)==2 and type(t[1]) is int and t[1]>=0) or (t[0] in ('R','E','I','Q') and len(t)==3 and all(type(x) is int and 0<=x<j for x in t[1:]))
 done=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':f=native(r['parent'],r['export'],[imp(c,i) for i in r['args']])
  elif r['rule']=='MP':
   p,q=r['args'];assert 0<=p<j and 0<=q<j
   t=pool[done[p]];assert t[0]=='I' and t[1]==done[q];f=t[2]
  else:
   assert r['rule']=='GEN';x,p=r['args'];assert 0<=p<j
   label=imp(c,x);assert pool[label][0]=='NUM';f=term('Q',label,done[p])
  assert f==imp(c,r['formula']);done.append(f)
 assert c['endpoint']==len(done)-1 and done[-1]==imp(c,c['output'])==term('I',form(new),form(old))
check(link)
negative=[]
def bad(name,edit):
 c=copy.deepcopy(link);edit(c)
 try:check(c)
 except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError('accepted negative '+name)
bad('wrong clause',lambda c:c['actual_PS_P0_Gamma10'].__setitem__(2,12144))
bad('missing dependency pin',lambda c:c['parent_pins'].pop('edge'))
bad('missing private capture',lambda c:c['definitions'].__setitem__('OriginalOldGamma10At26',c['definitions']['OuterAlignedOldGamma10']))
bad('no paid filter alpha',lambda c:next(r for r in c['proof'] if r.get('parent')=='filter').__setitem__('export','Alpha'))
bad('invented rule',lambda c:c['proof'][0].__setitem__('rule','AXIOM'))
mi=next(i for i,r in enumerate(link['proof']) if r['rule']=='MP');gi=next(i for i,r in enumerate(link['proof']) if r['rule']=='GEN')
bad('MP forward',lambda c:c['proof'][mi]['args'].__setitem__(0,10000))
bad('GEN forward',lambda c:c['proof'][gi]['args'].__setitem__(1,10000))
bad('wrong endpoint',lambda c:c.__setitem__('output',c['definitions']['ActualGamma10']))
for alias in ('edge','app','wellA','wellB','well_output','outer','filter'):
 idx=next(i for i,r in enumerate(link['proof']) if r.get('parent')==alias)
 bad(alias+' wrong formula',lambda c,i=idx:c['proof'][i].__setitem__('formula',c['definitions']['ActualGamma10']))
for alias in ('outer','filter'):
 for which in (0,-1):
  c=copy.deepcopy(cs[alias]);c['templates'][-1]['disequalities'].pop(which)
  try:replay(c)
  except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(alias+' deleted guard '+str(which))
  else:raise AssertionError('guard deletion accepted')
 for mode in ('reverse','HYP','SUBST'):
  c=copy.deepcopy(cs[alias]);s=c['templates'][-1]
  if mode=='reverse':
   t=c['terms'][s['output']];c['terms'].append(['I',t[2],t[1]]);s['output']=len(c['terms'])-1
  else:s['proof'][0]['rule']=mode
  try:replay(c)
  except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(alias+' '+mode)
  else:raise AssertionError('native corruption accepted')
# Actual forbidden schema calls must reject independently of the linked row.
for r in (5,37):
 for name in ('uPSGamma9EdgeOldToActual','uPSGamma9EdgeActualToOld'):
  try:native('edge',name,[term('NUM',r)])
  except AssertionError:negative.append('edge forbidden '+str(r)+' '+name)
  else:raise AssertionError('forbidden edge accepted')
assert time.monotonic()-start<25
report={'status':'INDEPENDENT_NEW_ALPHA_AND_LINK_PASS_SHARED_AUDITS_SEPARATE','certificate_sha256':LP,
'new_native_children':{a:spec[a][1] for a in ('outer','filter')},'parents_replayed':{a:len(c['templates']) for a,c in cs.items()},
'linked_rows':len(link['proof']),'negative_controls':negative,'seconds':time.monotonic()-start,
'new_capture_checks':['whole free17->26 makes B101','outer101->30 makes inner102','member6/7/102->34/35/36'],
'shared_dependency_status':'Exact concrete applications and every native row replay here. Broader independent source audits of shared Gamma8 App/Well and Gamma9 edge are not claimed as completed by this review.',
'utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
p=Path(__file__).with_name('deep-u-ps-gamma10-independent-check.json');assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))

