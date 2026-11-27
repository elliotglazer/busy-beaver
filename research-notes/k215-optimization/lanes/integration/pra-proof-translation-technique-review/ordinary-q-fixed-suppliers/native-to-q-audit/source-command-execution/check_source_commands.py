"""Bounded independent source binding and symbolic command calculation. No runtime replay."""
from pathlib import Path
import hashlib,json,time,copy
START=time.perf_counter(); W=Path.cwd(); OUT=Path(__file__).resolve().parent
SRC=W/'lanes/q-machine/viable-alternative/q-full218/source.sites.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(SRC)=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
rows=json.loads(SRC.read_text()); assert len(rows)==4702
spans={}
for i,(p,o,r) in enumerate(rows):
 for k in range(len(p)+1):
  q=p[:k]
  if q not in spans:spans[q]=[i,i+1]
  else:spans[q][1]=i+1
leaves={p:i for i,(p,_,_) in enumerate(rows)}
def locate(p):
 if p in spans:return spans[p][0]
 for k in range(len(p),-1,-1):
  if p[:k] in leaves and set(p[k:])<= {'0'}:return leaves[p[:k]]
 raise AssertionError(('locate',p))
def after(p):
 if not p or set(p)=={'1'}:return None
 return locate(format(int(p,2)+1,'0'+str(len(p))+'b'))
def cut(p,bit,k):
 pos=[i for i,b in enumerate(p) if b==bit]
 return p[:pos[-k]] if len(pos)>=k else ''
def resolve(rs):
 out=[]
 for p,o,r in rs:
  if o=='CI':a=('inc',r,after(p))
  elif o=='CD':a=('dec',r,after(cut(p,'0',1)),after(p))
  elif o=='CB':a=('jump',after(cut(p,'0',r)))
  elif o=='CC':a=('jump',locate(cut(p,'1',r)))
  else:assert o=='CH';a=('halt',)
  out.append(a)
 return out
G=resolve(rows)
assert [i for i,x in enumerate(G) if x[0]=='halt']==[10]
def inc(r,k):return ('inc',r,k)
def dec(r,z,k):return ('dec',r,z,k)
def jump(k):return ('jump',k)
def shift(xs,b):
 return [tuple([x[0],x[1]]+[v+b for v in x[2:]]) if x[0] in ('inc','dec') else (x[0],x[1]+b) for x in xs]
PUSH=[dec(1,3,1),inc(6,2),jump(0),dec(2,6,4),inc(1,5),jump(3),dec(1,10,7),inc(7,8),inc(6,9),jump(6),dec(6,16,11),inc(7,12),dec(6,15,13),inc(1,14),jump(12),jump(6),dec(7,19,17),inc(2,18),jump(16)]
PART=[dec(2,8,1),inc(7,2),dec(6,4,3),jump(7),dec(7,7,5),inc(6,6),jump(4),jump(0),dec(7,11,9),inc(2,10),jump(8)]
PAIR=[dec(1,4,1),inc(7,2),inc(6,3),jump(0),dec(6,10,5),inc(7,6),dec(6,9,7),inc(1,8),jump(6),jump(0)]
TIMES=[dec(7,6,1),inc(1,2),inc(1,3),inc(1,4),inc(1,5),jump(0)]
CONS=PART+shift(PAIR,11)+shift(TIMES,21)
def cp(r):return [dec(r,4,1),inc(1,2),inc(6,3),jump(0),dec(6,7,5),inc(r,6),jump(4)]
def read(src,dst):
 a=PART+[dec(6,14,12),inc(5,13),jump(11)]
 return [tuple([x[0],src if x[1]==2 else dst if x[1]==5 else x[1]]+list(x[2:])) if x[0] in ('inc','dec') else x for x in a]
CMP=[dec(5,4,1),dec(6,3,2),jump(0),jump(5),dec(6,10,5),dec(5,7,6),jump(5),dec(6,9,8),jump(5),jump(12),dec(1,12,11),jump(10)]
T={'push':PUSH,'cons':CONS,'copyA':cp(3),'copyD':cp(4),'copyH':cp(5),'readH':read(8,5),'readD':read(8,4),'incT':[inc(1,1)]}
def tile(g,start,end):
 out=[]; i=start
 while i<end:
  hits=[(name,prog) for name,prog in T.items() if i+len(prog)<=end and g[i:i+len(prog)]==shift(prog,i)]
  assert len(hits)==1,('tile',i,[(x,len(y))for x,y in hits],g[i:i+4])
  name,prog=hits[0];out.append({'start':i,'stop':i+len(prog),'op':name});i+=len(prog)
 assert i==end
 return out
program=tile(G,50,4548)
def add(x,y):
 if x==0:return y
 if y==0:return x
 if isinstance(x,int) and isinstance(y,int):return x+y
 if isinstance(y,int) and isinstance(x,tuple) and x[0]=='add':return ('add',x[1],x[2]+y)
 if isinstance(y,int):return ('add',x,y)
 return ('sum',x,y)
I=lambda a,b:('I',a,b)
R=lambda a,b:add(I(a,b),1)
E=lambda a,b:add(I(a,b),3)
Q=lambda x,a:add(I(a,x),2)
N=lambda a:I(a,1)
Ex=lambda x,a:N(Q(x,N(a)))
And=lambda a,b:N(I(a,N(b)))
D=add('d','x');H=add('h','y');A='A'
rho=I(I(I(H,'d'),D),I(I(D,H),I(A,H)))
heads=[I(E(H,D),E(D,H)),I(Q(D,A),I(Q(D,I(A,H)),Q(D,H))),Ex(D,E(H,D)),I(E(H,D),I(R(A,H),R(A,D))),I(R(H,D),I(E(H,A),R(A,D))),I(Q(D,Q(A,H)),Q(A,Q(D,H))),I(Ex(D,Q(D,H)),H),rho,Q('d','h')]
u=R(H,D);z=E(H,D);X=R(z,u);Y=R(H,u);Z=E(u,D)
cadj=Ex(z,Q(u,And(I(I(Y,Z),X),I(X,I(Y,Z)))))
ve=I(E(H,D),Q(A,E(H,D)));vr=I(R(H,D),Q(A,R(H,D)))
gate=N(I(cadj,I(ve,N(vr))))
def symbolic(prog):
 t='t';st=[];regs={'copyA':'A','copyD':'d','copyH':'h'};reads=[];snap=[]
 for r in prog:
  op=r['op']
  if op=='push':st.insert(0,t);t=0
  elif op=='cons':assert st;t=I(st.pop(0),t)
  elif op=='incT':t=add(t,1)
  elif op in regs:t=add(t,regs[op])
  elif op=='readH':assert reads==[];reads.append('y');regs['copyH']=add('h','y')
  elif op=='readD':assert reads==['y'];reads.append('x');regs['copyD']=add('d','x')
  else:raise AssertionError(op)
  if r['stop'] in (503,2258,2449,4548):snap.append({'stop':r['stop'],'t':t,'stack':st.copy()})
 assert reads==['y','x']
 return t,st,regs,snap
actual=symbolic(program)
assert actual[0]==gate,('gate mismatch',actual[0],gate)
assert actual[1]==heads+['t'],('heads mismatch',actual[1],heads)
assert actual[2]=={'copyA':A,'copyD':D,'copyH':H}
assert [(a['stop'],a['t'],a['stack']) for a in actual[3]]==[(503,rho,[heads[8],'t']),(2258,heads[1],heads[2:]+['t']),(2449,heads[0],heads[1:]+['t']),(4548,gate,heads+['t'])]
# Exact command suffix and SHIFT prefix templates, independently listed from resolved semantics.
expected={}
def put(start,prog):
 for i,x in enumerate(shift(prog,start)):
  assert start+i not in expected;expected[start+i]=x
put(4548,[dec(3,4,1),inc(7,2),inc(6,3),jump(0)])
put(4552,CMP)
put(4564,[dec(7,3,1),inc(6,2),jump(0)])
put(4567,[dec(4,3,1),inc(5,2),jump(0)])
put(4570,CMP);expected[4582]=jump(4689)
put(4583,read(8,4));put(4597,PUSH);put(4616,cp(4));put(4623,CONS)
put(4650,[dec(1,3,1),inc(6,2),jump(0)])
mpcmp=[dec(5,4,1),dec(6,3,2),jump(0),jump(5),dec(6,10,5),dec(5,7,6),jump(5),dec(6,9,8),jump(5),jump(36)]
put(4653,mpcmp);put(4663,PUSH);put(4682,cp(4));expected[4689]=jump(25)
put(4690,[dec(1,3,1),inc(6,2),jump(0),dec(5,7,4),inc(1,5),inc(6,6),jump(3),dec(6,10,8),inc(5,9),jump(7),inc(6,11)])
expected[4701]=jump(0)
guard=[dec(5,4,1),dec(6,3,2),jump(0),jump(5),dec(6,10,5),dec(5,7,6),jump(5),dec(6,9,8),jump(5),jump(11),('halt',)]
for i,x in enumerate(guard):expected[i]=x
put(11,read(2,5))
for i,x in expected.items():assert G[i]==x,('suffix',i,G[i],x)
assert len(expected)==179
# Finite controls reject changed code and altered symbolic operand/addition semantics.
controls=[]
for name,i,j,val in [('push register',51,1,7),('cons zero edge',102,2,114),('AX guard',4556,2,4564),('MP true edge',4657,2,4689),('SHIFT halt guard',4,2,11)]:
 bad=copy.deepcopy(G);v=list(bad[i]);v[j]=val;bad[i]=tuple(v)
 try:
  if 50<=i<4548:tile(bad,50,4548)
  else:assert all(bad[k]==v for k,v in expected.items())
 except AssertionError:controls.append(name)
 else:raise AssertionError(('control accepted',name))
bad=copy.deepcopy(program)
for row in bad:
 if row['op']=='readH':row['op']='readD';break
try:symbolic(bad)
except AssertionError:controls.append('read order')
else:raise AssertionError('read order accepted')
wrong=heads.copy();wrong[8]=Q(D,H);assert actual[1]!=wrong+['t'];controls.append('old cache substitution')
assert actual[0]!=N(I(ve,I(vr,N(cadj))));controls.append('EMT instead of TEM')
assert len(controls)==8
pins=[]
for name in ['Semantics','CyclicDriver','CopyToT','AXPushBinding','AXPushParam','AXPushParamSteps','AXPushParamDrains','AXPair','AXPairSteps','AXPairDrains','AXTimes4','UnpairPartial','UnpairPartialSteps','AXCons','AXGateCompare','AXGateCompareSteps','Unpair','UnpairRelocation','AXMacro','AXMacroSound','AXMacroRead','AXSymbolic']:
 p=W/f'lanes/bb196-lean-build/pa196/M6/Source/{name}.lean';pins.append({'path':str(p.relative_to(W)).replace('\\','/'),'sha256':sha(p)})
for rel in ['lanes/q-machine/viable-alternative/positive-native-compiler-q218-transfer.txt','lanes/q-machine/viable-alternative/q218-uniform-selector-correctness.txt','lanes/q-machine/viable-alternative/q218-bounded-persistent-enumeration.txt','lanes/champion-lean-build/project/Q218/Program.lean']:
 p=W/rel;pins.append({'path':rel,'sha256':sha(p)})
manifest={'source':str(SRC.relative_to(W)).replace('\\','/'),'source_sha256':sha(SRC),'registers':['N','T','W','A','D','H','X','Y','L'],'macro_templates':T,'comparator_template':CMP,'AX_emitter':program,'AX_reads':[r for r in program if r['op'].startswith('read')],'suffix_and_SHIFT_rows':[[i,expected[i]] for i in sorted(expected)],'symbolic_output':{'T_before_guards':gate,'W_prefix':heads+['t'],'D':D,'H':H,'snapshots':actual[3]},'proof_sources':pins}
(OUT/'source-binding.json').write_text(json.dumps(manifest,indent=2)+'\n')
receipt={'status':'PASS_FINITE_SOURCE_BINDING_AND_SYMBOLIC_CALCULATION','scope':'All-input execution is proved in accompanying source argument; this checker alone does not prove loops or physical coverage.','source_sha256':sha(SRC),'checker_sha256':sha(Path(__file__)),'binding_sha256':sha(OUT/'source-binding.json'),'AX_macros':len(program),'AX_rows':4498,'other_rows':len(expected),'controls':controls,'actual_seconds':time.perf_counter()-START}
(OUT/'source-check-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
