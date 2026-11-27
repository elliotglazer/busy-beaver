"""Independent literal-source and native review of C1 whole-P outer/guard proofs."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';start=time.monotonic()
spec={
'outer':('native-c1-whole-p-both-outer-certificate.json','39b2264ae1ec5c42bb94046fc34131b0e13379e047595ed27c57508259271ebd'),
'first':('native-c1-whole-p-first-outer-certificate.json','326d57a8975dd8278e06b0e4e8683c77f825ec3e4a96840c257b69b93e8b5e91'),
'well':('native-c1-p-well-guard-certificate.json','7c45244849ea776997d10a04c49466aad8719a2b71cade8153704afc259f368b'),
'subset':('native-c1-p-subset-guard-certificate.json','bc5ace2af1e03cb17b4434d61439c1a59c5a657980faede7476e3c927b83dd1c'),
'base':('native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'),
'witness':('native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'),
'x0':('x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')}
C={}
for key,(name,pin)in spec.items():
 raw=(K/name).read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==pin;C[key]=json.loads(raw)
 for j,t in enumerate(C[key]['terms']):
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0
  elif t[0]=='VAR':assert len(t)==3 and all(type(v)is str for v in t[1:])
  else:assert t[0]in('I','Q','R','E')and len(t)==3 and all(type(v)is int and 0<=v<j for v in t[1:])
ts=[];pool={}
def mk(*t):
 if t not in pool:pool[t]=len(ts);ts.append(t)
 return pool[t]
def imp(c,j):
 @lru_cache(None)
 def go(i):
  z=c['terms'][i]
  if z[0]=='NUM':return mk(*z)
  assert z[0]in('I','Q','R','E');return mk(z[0],go(z[1]),go(z[2]))
 return go(j)
N=lambda v:mk('NUM',v);F=N(1);I=lambda a,b:mk('I',a,b);Q=lambda v,a:mk('Q',N(v),a);R=lambda a,b:mk('R',N(a),N(b));Not=lambda a:I(a,F);And=lambda a,b:Not(I(a,Not(b)));Iff=lambda a,b:And(I(a,b),I(b,a));Or=lambda a,b:I(Not(a),b);Ex=lambda v,a:Not(Q(v,Not(a)))
def arr(j):assert ts[j][0]=='I';return ts[j][1:]
def both(j):p,f=arr(j);assert f==F;a,n=arr(p);b,f=arr(n);assert f==F;return a,b
def ex(j,v):q,f=arr(j);assert f==F and ts[q][0]=='Q'and ts[ts[q][1]]==('NUM',v);b,f=arr(ts[q][2]);assert f==F;return b
def allD(j,v):z=ts[j];assert z[0]=='Q'and ts[z[1]]==('NUM',v);return arr(z[2])
@lru_cache(None)
def fv(j):
 z=ts[j]
 if z[0]=='NUM':assert z[1]==1;return frozenset()
 if z[0]=='R':return frozenset(ts[v][1]for v in z[1:])
 if z[0]=='I':return fv(z[1])|fv(z[2])
 assert z[0]=='Q';return fv(z[2])-{ts[z[1]][1]}
@lru_cache(None)
def labs(j):
 z=ts[j]
 if z[0]=='NUM':return frozenset()
 if z[0]=='R':return frozenset(ts[v][1]for v in z[1:])
 if z[0]=='I':return labs(z[1])|labs(z[2])
 assert z[0]=='Q';return labs(z[2])|{ts[z[1]][1]}
captures=[]
@lru_cache(None)
def safe(j,x,y):
 if x==y or x not in fv(j):return j
 z=ts[j]
 if z[0]=='R':return R(*(y if ts[v][1]==x else ts[v][1]for v in z[1:]))
 if z[0]=='I':return I(safe(z[1],x,y),safe(z[2],x,y))
 assert z[0]=='Q';v=ts[z[1]][1];b=z[2]
 if v==x:return j
 if v==y:
  w=1+max({x,y}|set(labs(b)));captures.append((v,w,x,y));return Q(w,safe(safe(b,v,w),x,y))
 return Q(v,safe(b,x,y))
# Recover actual old P from the exact supplied witness, not only its metadata.
O,X=C['witness'],C['x0'];root=next(s for s in O['templates']if s['name']=='c1Coordinates_emptySourceHasTypedUCompositionWitnessFixed')
_,oldout=arr(imp(O,root['output']));_,j=both(ex(oldout,27));bundle,graphs=both(ex(j,28));_,j=both(bundle);_,j=both(j);original,_=both(j)
assert original==imp(O,7415)==imp(O,O['definitions']['P_row3'])
# Recover literal canonical P7079 from the actual C1 conclusion at same27/28.
j=imp(X,9457)
for v,n in((19,4),(21,4),(23,3),(25,3)):
 for z in(v,v+1):_,j=allD(j,z)
 for _ in range(n):_,j=arr(j)
_,co=arr(j);_,j=both(ex(co,27));_,j=both(ex(j,28));_,j=both(j);canonical,_=both(j)
assert canonical==imp(X,7079)
assert ts[original][0]=='Q'and ts[ts[original][1]]==('NUM',17)
first=Q(29,safe(ts[original][2],17,29));d,q=allD(first,29);assert ts[q][0]=='Q'and ts[ts[q][1]]==('NUM',21)
final=Q(29,I(d,Q(30,safe(ts[q][2],21,30))))
assert set(captures)=={(29,101,17,29)}
def fields(j,vs):
 ds=[]
 for v in vs:d,j=allD(j,v);ds.append(d)
 well,j=arr(j);subset,p0=arr(j);return ds,well,subset,p0
od,ow,os,op=fields(final,(29,30));nd,nw,ns,np=fields(canonical,(29,30))
assert [imp(C['outer'],i)for i in(8128,8341,23215,8733,9149)]==od+[ow,os,op]
assert [imp(X,i)for i in(723,728,3209,6112,7073)]==nd+[nw,ns,np]
assert op==safe(imp(O,7385),17,29)and safe(op,21,30)==op
assert fv(original)==fv(first)==fv(final)==fv(canonical)=={1,27}and fv(op)==fv(np)=={1,29}and op!=np
# Independently rebuild old/canonical Well and binary Subset, paying attention to ambient27.
dom=lambda x:Q(2,I(R(1,2),R(x,2)));al=lambda x,a:Q(x,I(dom(x),a));ed=lambda x,a:Ex(x,And(dom(x),a))
def nb(x,y,p=100):return And(Q(p,Iff(R(x,p),R(y,p))),Q(p,Iff(R(p,x),R(p,y))))
def single(x,s):return al(10,Iff(R(s,10),nb(10,x)))
def double(x,y,s):return al(10,Iff(R(s,10),Or(nb(10,x),nb(10,y))))
def pair(x,y,p):return ed(8,ed(9,And(single(x,8),And(double(x,y,9),double(8,9,p)))))
def app(row,x,y):return ed(5,And(R(row,5),pair(x,y,5)))
def well(row,s):return al(5,al(6,al(7,I(And(R(row,5),pair(6,7,5)),And(R(s,6),R(s,7))))))
def hd(x,d):v=19+d;return Q(v,I(R(1,v),R(x,v)))
def ha(d,fn):v=19+d;return Q(v,I(hd(v,d+1),fn(v,d+1)))
def he(d,fn):v=19+d;return Ex(v,And(hd(v,d+1),fn(v,d+1)))
def hs(x,s,d):return ha(d,lambda v,dd:Iff(R(s,v),nb(v,x,4096)))
def hb(x,y,s,d):return ha(d,lambda v,dd:Iff(R(s,v),Or(nb(v,x,4096),nb(v,y,4096))))
def hp(x,y,p,d):return he(d,lambda s,dd:he(dd,lambda t,ddd:And(hs(x,s,ddd),And(hb(x,y,t,ddd),hb(s,t,p,ddd)))))
def happ(row,x,y,d):return he(d,lambda p,dd:And(R(row,p),hp(x,y,p,dd)))
def hw(row,s,d):return ha(d,lambda p,dd:ha(dd,lambda x,ddd:ha(ddd,lambda y,dddd:I(And(R(row,p),hp(x,y,p,dddd)),And(R(s,x),R(s,y))))))
assert od==[dom(29),dom(30)]and nd==[hd(29,11),hd(30,12)]
assert ow==well(29,30)and nw==hw(29,30,12)
assert os==al(6,al(7,I(app(29,6,7),app(27,6,7))))
assert ns==ha(12,lambda x,d:ha(d,lambda y,dd:I(happ(29,x,y,dd),happ(27,x,y,dd))))
assert fv(ow)==fv(nw)=={1,29,30}and fv(os)==fv(ns)=={1,27,29}
# Literal finite-parent prefixes and exact closed roots.
B=C['base'];P=C['first']
assert P['parent_certificate_sha256']==spec['base'][1]and P['templates'][:97]==B['templates']and P['terms'][:len(B['terms'])]==B['terms']
assert P['definitions']=={'OriginalP7415':P['definitions']['OriginalP7415'],'FirstOuter29P':P['definitions']['FirstOuter29P']}
assert imp(P,P['definitions']['OriginalP7415'])==original and imp(P,P['definitions']['FirstOuter29P'])==first

def check_source(c,key):
 if key=='outer':
  assert c['parent_certificate_sha256']==spec['first'][1]and c['templates'][:98]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']and len(c['templates'])==99
  expected={'OriginalP7415':original,'FirstOuter29P':first,'OuterAlignedOldP29_30':final}
  assert set(c['definitions'])==set(expected)
  for name,f in expected.items():assert imp(c,c['definitions'][name])==f
  roots=[(97,'c1WholePFirstOuter17To29',I(original,first),59,9565),(98,'c1WholePBothOuterBinders',I(original,final),106,9134)]
 else:
  assert key in('well','subset')and c['parent_certificate_sha256']==spec['base'][1]and c['templates'][:97]==B['templates']and c['terms'][:len(B['terms'])]==B['terms']and len(c['templates'])==98
  assert c['aligned_whole_p_sha256']==spec['outer'][1]and c['full_x0_sha256']==spec['x0'][1]
  a,b=(nw,ow)if key=='well'else(ns,os)
  assert set(c['definitions'])=={'CanonicalGuard','AlignedOldGuard'}and imp(c,c['definitions']['CanonicalGuard'])==a and imp(c,c['definitions']['AlignedOldGuard'])==b
  roots=[(97,'c1CanonicalWell29_30ToAlignedOld',I(a,b),118,8777)]if key=='well'else[(97,'c1CanonicalSubset29_27ToAlignedOld',I(a,b),130,15431)]
 assert c['roots']==[roots[-1][1]]
 for idx,name,goal,n,rows in roots:
  sc=c['templates'][idx];assert sc['name']==name and not sc['parameters']and not sc['guards']and imp(c,sc['output'])==goal and len(sc['proof'])==rows
  guards=[]
  for x,y in sc['disequalities']:
   x,y=c['terms'][x],c['terms'][y];assert x[0]==y[0]=='NUM'and x[1]!=y[1];guards.append(tuple(sorted((x[1],y[1]))))
  assert len(guards)==len(set(guards))==n
 return roots
for key in('outer','well','subset'):check_source(C[key],key)
# Strict native replay includes all parent proofs in each certificate.
rp=M/'check-native-library-q218.py';assert hashlib.sha256(rp.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];counts={}
for key in('outer','well','subset'):
 done,_,_,rc=replay(C[key]);assert not rc.get('CODE_ALIAS_R00',0);counts[key]={'templates':len(done),'native_rows':sum(len(s['proof'])for s in C[key]['templates'])}
# Proof actually calls the first outer result, and has paid alpha/closedGEN rather than an output rewrite.
last=C['outer']['templates'][-1]
assert any(r['rule']=='CALL'and r['args'][0]=='c1WholePFirstOuter17To29'for r in last['proof'])
assert any(r['rule']=='GEN'and C['outer']['terms'][r['args'][0]]==['NUM',29]for r in last['proof'])
negative=[]
def bad(key,name,edit,source=False):
 assert time.monotonic()-start<25;c=copy.deepcopy(C[key]);edit(c)
 try:check_source(c,key)if source else replay(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(key+':'+name)
 else:raise AssertionError(('accepted mutation',key,name))
bad('outer','wrong_parent',lambda c:c.__setitem__('parent_certificate_sha256','0'*64),True)
bad('outer','omit_support_alpha',lambda c:c['definitions'].__setitem__('OuterAlignedOldP29_30',c['definitions']['FirstOuter29P']),True)
for key in('well','subset'):
 bad(key,'wrong_aligned_pin',lambda c:c.__setitem__('aligned_whole_p_sha256','0'*64),True)
 bad(key,'swap_guard_fields',lambda c:c['definitions'].__setitem__('CanonicalGuard',c['definitions']['AlignedOldGuard']),True)
for key,idx in(('outer',97),('outer',98),('well',97),('subset',97)):
 for mode in('HYP','selfMP','GEN_into27','missing_first_guard','missing_middle_guard','missing_last_guard'):
  def edit(c,idx=idx,mode=mode):
   sc=c['templates'][idx]
   if mode=='HYP':sc['proof'][0]['rule']='HYP'
   elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(sc['proof'])if r['rule']=='MP');r['args'][0]=j
   elif mode=='GEN_into27':
    if ['NUM',27] not in c['terms']:c['terms'].append(['NUM',27])
    next(r for r in sc['proof']if r['rule']=='GEN')['args'][0]=c['terms'].index(['NUM',27])
   else:sc['disequalities'].pop({'missing_first_guard':0,'missing_middle_guard':len(sc['disequalities'])//2,'missing_last_guard':-1}[mode])
  bad(key,str(idx)+'_'+mode,edit)
for key in('well','subset'):
 def probe(c):
  r=next(r for r in c['templates'][-1]['proof']if r['rule']=='CALL'and r['args'][0]=='neighborhoodProbe4096To100');r['args'][0]='neighborhoodProbe100To4096'
 bad(key,'wrong_probe_direction',probe)
assert time.monotonic()-start<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C1_WHOLE_P_OUTER_AND_GUARDS_PASS','pins':{k:v[1]for k,v in spec.items()},'source_P':7415,'canonical_P':7079,'old_fields':[8128,8341,23215,8733,9149],'canonical_fields':[723,728,3209,6112,7073],'captures':captures,'P_free':[1,27],'P0_free':[1,29],'native_replays':counts,'negative_controls':negative,'seconds':time.monotonic()-start,'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Exact paid whole-P outer17/21->29/30 and contravariant Well/Subset. P0_9149->7073, complete P/C1 and kernel closure remain open.'}
with(H/'c1-p-outer-and-guards-independent-check.json').open('x',encoding='utf-8',newline='\n')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
