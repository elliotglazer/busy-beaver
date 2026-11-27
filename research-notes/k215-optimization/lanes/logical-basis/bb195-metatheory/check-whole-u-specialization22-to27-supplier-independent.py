"""Independent exact source, native inputs and nine-row whole-U specialization."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus';START=time.monotonic()
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
UPIN='2b7f0c3c760222d6590cca99f8284b8f69859f609d588a74e342407a16c094bf'
XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
WP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
LINKPIN='aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6'
PINS={'transport':'ccd7deb83985e3f9f06a86d47e996d71449c800063e5379e0f2dcccc7dad4ad0','vacuity':'70d45f46caf167aa5d733594043fb2fe2e546bc4efda3bd89547c9c2b5e3d84d','ops':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}
paths={'transport':E/'native-whole-c2-u-conditional-transport22-to27-certificate.json','vacuity':E/'native-whole-c2-u-free27-vacuity22-certificate.json','ops':K/'native-neighborhood-probe-change-certificate.json'}
parents={k:load(paths[k],pin)for k,pin in PINS.items()}
X=load(K/'x0-full-definition-block-v1.json',XP);O=load(K/'native-c2-whole-witness-coordinate-certificate.json',WP);U=load(K/'native-whole-c2-u-forward-linked-certificate.json',UPIN);C=load(E/'native-whole-c2-u-specialization22-to27-linked-certificate.json',LINKPIN)
ts=[];pool={}
def mk(*x):
 if x not in pool:assert len(ts)<50000;pool[x]=len(ts);ts.append(x)
 return pool[x]
N=lambda n:mk('NUM',n)
I=lambda a,b:mk('I',a,b)
Q=lambda z,a:mk('Q',N(z),a)
F=N(1)
def local(c):
 r=[]
 for j,t in enumerate(c['terms']):
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0;r.append(N(t[1]))
  else:assert t[0]in('R','E','I','Q')and len(t)==3 and all(type(v)is int and 0<=v<j for v in t[1:]);r.append(mk(t[0],r[t[1]],r[t[2]]))
 return r
def it(c,j,bindings=()):
 b=dict(bindings)
 @lru_cache(None)
 def go(v):
  if v in b:return b[v]
  t=c['terms'][v]
  if t[0]=='NUM':return N(t[1])
  assert t[0]in('R','E','I','Q');return mk(t[0],go(t[1]),go(t[2]))
 return go(j)
def imp(j):assert ts[j][0]=='I';return ts[j][1:]
def both(j):
 p,f=imp(j);assert f==F;a,p=imp(p);b,f=imp(p);assert f==F;return a,b
def ex(j,z):
 q,f=imp(j);assert f==F and ts[q][:2]==('Q',N(z));b,f=imp(ts[q][2]);assert f==F;return b
def ad(j,z):assert ts[j][:2]==('Q',N(z));return imp(ts[j][2])
@lru_cache(None)
def fv(j):
 t=ts[j]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':return frozenset(ts[v][1]for v in t[1:])
 if t[0]=='I':return fv(t[1])|fv(t[2])
 assert t[0]=='Q';return fv(t[2])-{ts[t[1]][1]}
@lru_cache(None)
def labs(j):
 t=ts[j]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':return frozenset(ts[v][1]for v in t[1:])
 if t[0]=='I':return labs(t[1])|labs(t[2])
 assert t[0]=='Q';return labs(t[2])|{ts[t[1]][1]}
# Recover both U formulas from their actual enclosing C2 witnesses.
j=it(X,X['roots']['X0Constant_X17'])
for z in(19,20,21):_,j=ad(j,z)
for _ in range(5):_,j=imp(j)
_,j=both(ex(j,22));_,j=both(ex(j,23));_,j=both(j);_,j=both(j);nu,_=both(j)
sc=next(t for t in O['templates']if t['name']=='c2Coordinates_emptySourceHasTypedUConstantMapWitnessFixed')
_,j=imp(it(O,sc['output']));_,j=both(ex(j,22));payload,_=both(ex(j,23));_,j=both(payload);_,j=both(j);_,j=both(j);ou,_=both(j)
assert ou==it(O,18676) and nu==it(X,13199) and nu!=it(X,9325)
A=I(ou,nu);assert A==it(U,U['output'])and fv(A)=={1,22}
captures=Counter()
@lru_cache(None)
def sub(j,x,y):
 if x==y or x not in fv(j):return j
 t=ts[j]
 if t[0]=='R':return mk('R',*(N(y)if ts[v]==('NUM',x)else v for v in t[1:]))
 if t[0]=='I':return I(sub(t[1],x,y),sub(t[2],x,y))
 assert t[0]=='Q';z=ts[t[1]][1];body=t[2]
 if z==x:return j
 if z==y:
  fresh=1+max(labs(body)|{x,y});captures[(j,x,y,z,fresh)]+=1
  body=sub(body,z,fresh);z=fresh
 return Q(z,sub(body,x,y))
B=sub(A,22,27)
assert fv(B)=={1,27}and len(captures)==1
cap,count=next(iter(captures.items()));assert count==1 and cap[1:]==(22,27,27,4097)
@lru_cache(None)
def unsafe(j,x,y):
 if x not in fv(j):return j
 t=ts[j]
 if t[0]=='R':return mk('R',*(N(y)if ts[v]==('NUM',x)else v for v in t[1:]))
 if t[0]=='I':return I(unsafe(t[1],x,y),unsafe(t[2],x,y))
 assert t[0]=='Q';z=ts[t[1]][1]
 return j if z==x else Q(z,unsafe(t[2],x,y))
raw=unsafe(A,22,27);assert raw!=B and 4097 not in labs(A) and 4097 in labs(B)
EQ=mk('E',N(27),N(22));expected={'transport':I(EQ,I(A,B)),'vacuity':I(B,Q(22,B))}
exports={'transport':'c2WholeUImplicationTransport22To27','vacuity':'c2WholeUFree27InstanceVacuity22'}
reader=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
done={};stats={}
for key,c in parents.items():
 assert time.monotonic()-START<25
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 if key!='ops':
  assert c['parent_certificate_sha256']==PINS['ops']and c['source_whole_u_sha256']==UPIN
  assert c['templates'][:97]==parents['ops']['templates']and c['terms'][:len(parents['ops']['terms'])]==parents['ops']['terms']and len(c['templates'])==98
  assert c['roots']==[exports[key]]
  assert it(c,c['definitions']['ExactC2UImplication'])==A and it(c,c['definitions']['ExactCaptureSafeFree27Instance'])==B
  s=c['templates'][-1];assert not s['parameters']and not s['guards']and it(c,s['output'])==expected[key]
  assert all(c['terms'][x][0]==c['terms'][y][0]=='NUM'and c['terms'][x][1]!=c['terms'][y][1]for x,y in s['disequalities'])
 r,sizes,depths,counts=replay(c);assert not counts.get('CODE_ALIAS_R00',0);done[key]=r
 stats[key]={'sha256':PINS[key],'templates':len(r),'rows':sum(len(t['proof'])for t in c['templates'])}
def call(alias,name,args):
 s=done[alias][name];assert len(args)==len(s['parameters'])and not s['guards'];bd=tuple(zip(s['parameters'],args))
 for x,y in s['disequalities']:
  a,b=ts[it(parents[alias],x,bd)],ts[it(parents[alias],y,bd)];assert a[0]==b[0]=='NUM'and a[1]!=b[1]
 return it(parents[alias],s['output'],bd)
allowed={('transport',exports['transport']),('vacuity',exports['vacuity']),('ops','exchange'),('ops','nativeSpecializationQuantifiedInputs')}
def check(c):
 assert c['format']=='exact-whole-c2-u-specialization22-to27-linked-v1'and c['parent_pins']==PINS and c['whole_c2_u_source_sha256']==UPIN
 cm=local(c);d=c['definitions'];assert set(d)=={'ExactC2UImplication','CaptureSafeFree27Instance','GeneralizedC2UImplication'}
 assert cm[d['ExactC2UImplication']]==A and cm[d['CaptureSafeFree27Instance']]==B and cm[d['GeneralizedC2UImplication']]==Q(22,A)
 out=[];gens=[];calls=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   assert(r['parent'],r['export'])in allowed;args=tuple(cm[v]for v in r['args']);f=call(r['parent'],r['export'],args);calls.append((r['parent'],r['export'],args))
  elif r['rule']=='MP':
   p,q=r['args'];assert type(p)is type(q)is int and 0<=p<j and 0<=q<j;x,f=imp(out[p]);assert x==out[q]
  else:
   assert r['rule']=='GEN';v,p=r['args'];assert type(p)is int and 0<=p<j and ts[cm[v]][0]=='NUM';f=mk('Q',cm[v],out[p]);gens.append((j,ts[cm[v]][1]))
  assert f==cm[r['formula']];out.append(f)
 assert len(out)==9 and gens==[(3,22),(5,22)]and c['endpoint']==8 and cm[c['output']]==out[-1]==I(Q(22,A),B)
 assert out[0]==expected['transport']and out[2]==I(A,I(EQ,B))and out[4]==expected['vacuity']
 assert calls==[('transport',exports['transport'],()),('ops','exchange',(EQ,A,B)),('vacuity',exports['vacuity'],()),('ops','nativeSpecializationQuantifiedInputs',(N(22),N(27),A,B))]
 return out
out=check(C)
negative=[]
def put(c,j):
 ts1=c['terms'];idx={tuple(t):i for i,t in enumerate(ts1)}
 @lru_cache(None)
 def go(v):
  t=ts[v];u=t if t[0]=='NUM'else(t[0],go(t[1]),go(t[2]))
  if u not in idx:idx[u]=len(ts1);ts1.append(list(u))
  return idx[u]
 return go(j)
def reject(name,edit):
 assert time.monotonic()-START<25
 c=copy.deepcopy(C);edit(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
 else:raise AssertionError(('corruption accepted',name))
def wrong(c,j):c['output']=put(c,j);c['proof'][-1]['formula']=c['output']
reject('capture-unsafe specialized output',lambda c:wrong(c,I(Q(22,A),raw)))
reject('capture-unsafe B definition',lambda c:c['definitions'].__setitem__('CaptureSafeFree27Instance',put(c,raw)))
reject('specialized theorem without H',lambda c:wrong(c,B))
reject('unquantified premise',lambda c:wrong(c,I(A,B)))
reject('wrong quantifier27',lambda c:wrong(c,I(Q(27,A),B)))
reject('reversed specialization',lambda c:wrong(c,I(B,Q(22,A))))
reject('forged transport pin',lambda c:c['parent_pins'].__setitem__('transport','0'*64))
reject('invented H premise',lambda c:c['proof'][0].__setitem__('rule','HYP'))
reject('wrong equality orientation',lambda c:c['proof'][1]['args'].__setitem__(0,put(c,mk('E',N(22),N(27)))))
reject('wrong specialization label',lambda c:c['proof'][6]['args'].__setitem__(0,put(c,N(27))))
reject('wrong Hprime in specialization',lambda c:c['proof'][6]['args'].__setitem__(3,put(c,A)))
reject('omitted target vacuity',lambda c:c['proof'][-1]['args'].__setitem__(1,3))
for j in(3,5):reject('wrong GEN '+str(j),lambda c,j=j:c['proof'][j]['args'].__setitem__(0,put(c,N(27))))
reject('self MP',lambda c:c['proof'][7]['args'].__setitem__(1,7))
# Meaningful finite-native corruptions, including the guards of each new root.
for key in('transport','vacuity'):
 c=parents[key];root=c['templates'][-1]
 for mode in('guard_first','guard_middle','guard_last','open_HYP','self_MP','wrong_output'):
  assert time.monotonic()-START<25
  bad=copy.deepcopy(c);r=bad['templates'][-1]
  if mode.startswith('guard_'):
   idx={'guard_first':0,'guard_middle':len(r['disequalities'])//2,'guard_last':len(r['disequalities'])-1}[mode];r['disequalities'].pop(idx)
  elif mode=='open_HYP':r['proof'][0]['rule']='HYP'
  elif mode=='self_MP':
   j=next(j for j,q in enumerate(r['proof'])if q['rule']=='MP');r['proof'][j]['args'][0]=j
  else:r['output']=bad['definitions']['ExactCaptureSafeFree27Instance']
  try:replay(bad)
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(key+':'+mode)
  else:raise AssertionError(('bad native parent accepted',key,mode))
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_WHOLE_U_SPECIALIZATION_SUPPLIER_PASS','certificate_sha256':LINKPIN,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_pins':{'whole_U':UPIN,'full_X0':XP,'old_witness':WP},'native_parents':stats,'substitution':[22,27],'capture_event':[27,4097],'capture_count':1,'input_free_labels':[1,22],'target_free_labels':[1,27],'new_native_root_rows':{k:len(parents[k]['templates'][-1]['proof'])for k in('transport','vacuity')},'native_guard_counts':{k:len(parents[k]['templates'][-1]['disequalities'])for k in('transport','vacuity')},'linked_rows':9,'GEN_rows':[[3,22],[5,22]],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact closed native Q22H -> capture-safe S(H,22,27), with whole-source reconstruction and finite parent/link replay. This conditional supplier does not consume or assume a theorem Q22H. Actual whole-H proof, GEN22 and final MP remain separate. No C1 endpoint alpha, fullC1 or kernel claim.'}
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with(H/'whole-u-specialization22-to27-supplier-independent-check.json').open('xb')as f:f.write(raw)
print(json.dumps(report,indent=2))

