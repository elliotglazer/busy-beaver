"""Independent source-command audit; no producer imports and no numeric runtime traces."""
from pathlib import Path
import json,hashlib,time,copy
START=time.perf_counter();HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[4]
AUTHOR=ROOT/'lanes/integration/pra-proof-translation-technique-review/ordinary-q-fixed-suppliers/native-to-q-audit/source-command-execution'
PINS={AUTHOR/'source-command-execution-proof-v1.txt':'8255dbadd481c8bafc21ccc3682b5d0e5eadea59d21c871422de7c4c2a22d7e2',AUTHOR/'source-binding.json':'edd97770aded9a5453a5c0f5291cb72a3725b6a1d56b85248cb8de719b336c11',ROOT/'lanes/q-machine/viable-alternative/q-full218/source.sites.json':'70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd',HERE/'source-intake-v1.json':'f994934fb1e195e3dc79f0796783442a34da8771a2e97dd8e36573aca5668fee'}
inputs={}
def terms(t):
 if isinstance(t,dict):return 1+sum(1+terms(v) for v in t.values())
 if isinstance(t,list):return 1+sum(terms(v) for v in t)
 return 1
for path,sha in PINS.items():
 raw=path.read_bytes();assert len(raw)<3*1024*1024 and hashlib.sha256(raw).hexdigest()==sha
 inputs[str(path.relative_to(ROOT))]={'sha256':sha,'bytes':len(raw)}
 if path.suffix=='.json':assert terms(json.loads(raw))<50000
sites=json.loads((ROOT/'lanes/q-machine/viable-alternative/q-full218/source.sites.json').read_bytes())
binding=json.loads((AUTHOR/'source-binding.json').read_bytes())
intake=json.loads((HERE/'source-intake-v1.json').read_bytes())
for rel,info in intake['inputs'].items():
 raw=(ROOT/rel).read_bytes();assert hashlib.sha256(raw).hexdigest()==info['sha256'];inputs[rel]=info
for item in binding['proof_sources']:
 raw=(ROOT/item['path']).read_bytes();assert hashlib.sha256(raw).hexdigest()==item['sha256']
# Independent literal path resolution from the inspected Syntax.lean definition.
leaves={s[0]:i for i,s in enumerate(sites)};left={}
for i,(path,op,arg) in enumerate(sites):
 assert op in ['CI','CD','CB','CC','CH'] and set(path)<={'0','1'}
 for n in range(len(path)+1):left.setdefault(path[:n],i)
def locate(path):
 if path in left:return left[path]
 for n in range(len(path),-1,-1):
  if path[:n] in leaves and set(path[n:])<={'0'}:return leaves[path[:n]]
 raise ValueError('unresolved prefix')
def cut(path,bit,n):
 if n==0:return path
 for k in range(len(path)-1,-1,-1):
  if path[k]==bit:
   n-=1
   if n==0:return path[:k]
 raise ValueError('cut underflow')
def after(path):
 k=path.rfind('0')
 return None if k<0 else locate(path[:k]+'1'+'0'*(len(path)-k-1))
def resolve(s):
 path,op,arg=s
 if op=='CI':return ['inc',arg,after(path)]
 if op=='CD':return ['dec',arg,after(cut(path,'0',1)),after(path)]
 if op=='CB':return ['jump',after(cut(path,'0',arg))]
 if op=='CC':return ['jump',locate(cut(path,'1',arg))]
 return ['halt']
graph=[resolve(s) for s in sites];assert len(graph)==4702 and len(left)==9403
assert hashlib.sha256(json.dumps(graph,separators=(',',':')).encode()).hexdigest()==intake['graph_sha256']
# Independently defined loops, from their primitive execution recurrence.
def relocate(rows,b):
 out=[]
 for r in rows:
  q=r[:];first=2 if r[0] in ['inc','dec'] else 1
  for j in range(first,len(q)):q[j]+=b
  out.append(q)
 return out
def cat(*blocks):
 out=[]
 for b in blocks:out.extend(relocate(b,len(out)))
 return out
def drain(a,b):return [['dec',a,3,1],['inc',b,2],['jump',0]]
def fork(a,b,c):return [['dec',a,4,1],['inc',b,2],['inc',c,3],['jump',0]]
def cp(r):return cat(fork(r,1,6),drain(6,r))
def part(j):return [['dec',j,8,1],['inc',7,2],['dec',6,4,3],['jump',7],['dec',7,7,5],['inc',6,6],['jump',4],['jump',0]]+relocate(drain(7,j),8)
def unpair(j,k):return cat(part(j),drain(6,k))
pair=fork(1,7,6)+[['dec',6,10,5],['inc',7,6],['dec',6,9,7],['inc',1,8],['jump',6],['jump',0]]
push=cat(drain(1,6),drain(2,1),pair,drain(7,2))
times4=[['dec',7,6,1],['inc',1,2],['inc',1,3],['inc',1,4],['inc',1,5],['jump',0]]
cons=cat(part(2),pair,times4)
templates={'push':push,'cons':cons,'copyA':cp(3),'copyD':cp(4),'copyH':cp(5),'readH':unpair(8,5),'readD':unpair(8,4),'incT':[['inc',1,1]]}
cmp=[['dec',5,4,1],['dec',6,3,2],['jump',0],['jump',5],['dec',6,10,5],['dec',5,7,6],['jump',5],['dec',6,9,8],['jump',5],['jump',12],['dec',1,12,11],['jump',10]]
assert templates==binding['macro_templates'] and cmp==binding['comparator_template']
# Complete independent suffix/guard specification. Actual ports remain literal.
other={}
def put(b,rows):
 for i,r in enumerate(relocate(rows,b)):
  assert b+i not in other;other[b+i]=r

def shortcmp(b,eq,neq):
 rr=relocate(cmp[:10],b);rr[4][2]=eq;rr[9][1]=neq
 for i,r in enumerate(rr):
  assert b+i not in other;other[b+i]=r
shortcmp(0,10,11);other[10]=['halt'];put(11,unpair(2,5))
put(4548,fork(3,7,6));put(4552,cmp);put(4564,drain(7,6));put(4567,drain(4,5));put(4570,cmp);other[4582]=['jump',4689]
put(4583,unpair(8,4));put(4597,push);put(4616,cp(4));put(4623,cons);put(4650,drain(1,6));shortcmp(4653,4663,4689);put(4663,push);put(4682,cp(4));other[4689]=['jump',25]
put(4690,drain(1,6));put(4693,fork(5,1,6));put(4697,drain(6,5));other[4700]=['inc',6,4701];other[4701]=['jump',0]
assert len(other)==179 and set(other)==set(range(25))|set(range(4548,4702))
assert [[i,other[i]] for i in sorted(other)]==binding['suffix_and_SHIFT_rows']
ops=binding['AX_emitter'];assert len(ops)==342

def check_graph(g,operations=ops):
 cursor=50
 for item in operations:
  a,b,op=item['start'],item['stop'],item['op'];assert a==cursor and b-a==len(templates[op])
  assert g[a:b]==relocate(templates[op],a),(a,op)
  cursor=b
 assert cursor==4548
 for i,r in other.items():assert g[i]==r,i
 assert g[48]==['dec',3,4690,49] and g[49]==['dec',3,4583,50]
 assert [i for i,r in enumerate(g) if r==['halt']]==[10]
 assert all(r[1]!=0 for i,r in enumerate(g) if i in other or 50<=i<4548 if r[0] in ['inc','dec'])
check_graph(graph)
# Own symbolic semantics, justified by the loop proofs audited in the note.
def add(a,b):
 parts=[];num=0
 def collect(z):
  nonlocal num
  if type(z)is int:num+=z
  elif isinstance(z,tuple) and z[0]=='+':
   for y in z[1:]:collect(y)
  else:parts.append(z)
 collect(a);collect(b);parts.sort(key=repr)
 if num:parts.append(num)
 if not parts:return 0
 if len(parts)==1:return parts[0]
 return ('+',*parts)
def I(a,b):
 if type(a)is int and type(b)is int:return 2*(a+b)*(a+b+1)+4*b
 return ('I',a,b)
Q=lambda x,a:add(I(a,x),2)
R=lambda a,b:add(I(a,b),1)
E=lambda a,b:add(I(a,b),3)
N=lambda a:I(a,1)
EX=lambda x,a:N(Q(x,N(a)))
AND=lambda a,b:N(I(a,N(b)))
A='A';d='d';h='h';t='t';D=add(d,'x');H=add(h,'y')
r9=Q(d,h);r8=I(I(I(H,d),D),I(I(D,H),I(A,H)))
r7=I(EX(D,Q(D,H)),H);r6=I(Q(D,Q(A,H)),Q(A,Q(D,H)))
r5=I(R(H,D),I(E(H,A),R(A,D)));r4=I(E(H,D),I(R(A,H),R(A,D)))
r3=EX(D,E(H,D));r2=I(Q(D,A),I(Q(D,I(A,H)),Q(D,H)));r1=I(E(H,D),E(D,H))
u=R(H,D);z=E(H,D);X=R(z,u);Y=I(R(H,u),E(u,D))
CADJ=EX(z,Q(u,AND(I(Y,X),I(X,Y))))
Ev=I(E(H,D),Q(A,E(H,D)));Mv=I(R(H,D),Q(A,R(H,D)))
G=N(I(CADJ,I(Ev,N(Mv))))
expected_stack=[r1,r2,r3,r4,r5,r6,r7,r8,r9,t]

def fold(operations):
 T=t;DD=d;HH=h;stack=[];tail=('P','y',('P','x','ell'));snap={};reads=[]
 for item in operations:
  op=item['op']
  if op=='push':stack.insert(0,T);T=0
  elif op=='cons':assert stack;T=I(stack.pop(0),T)
  elif op=='copyA':T=add(T,A)
  elif op=='copyD':T=add(T,DD)
  elif op=='copyH':T=add(T,HH)
  elif op=='incT':T=add(T,1)
  elif op in ['readH','readD']:
   assert type(tail)is tuple and tail[0]=='P';v=tail[1];tail=tail[2];reads.append((item['start'],op,v))
   if op=='readH':HH=add(HH,v)
   else:DD=add(DD,v)
  else:raise ValueError(op)
  if item['stop'] in [503,2258,2449,4548]:snap[item['stop']]=(T,stack[:])
 return T,stack,DD,HH,tail,snap,reads
T,stack,DD,HH,tail,snap,reads=fold(ops)
assert (T,stack,DD,HH,tail)==(G,expected_stack,D,H,'ell')
assert snap[503]==(r8,[r9,t]) and snap[2258]==(r2,expected_stack[2:]) and snap[2449]==(r1,expected_stack[1:]) and snap[4548]==(G,expected_stack)
assert reads==[(131,'readH','y'),(224,'readD','x')]
# Controls operate on decoded edges/symbolic recurrences, not only hash mismatch.
controls=[]
def reject(label,fn):
 try:fn()
 except (AssertionError,ValueError,IndexError):controls.append(label);return
 raise AssertionError('Accepted mutation '+label)
def require(x):assert x
for name,site,col,value in [('push-register',50,1,2),('cons-zero-edge',102,2,111),('AX-comparison-jump',4555,1,4562),('MP-equality-port',4657,2,4689),('SHIFT-halt-zero-edge',4,2,11),('frame-register-N-clobber',4700,1,0)]:
 bad=copy.deepcopy(graph);bad[site][col]=value
 reject(name,lambda bad=bad:check_graph(bad))
reject('missing-macro',lambda:check_graph(graph,ops[1:]))
badops=copy.deepcopy(ops)
for op in badops:
 if op['start']==131:op['op']='readD'
reject('read-order-cache',lambda:require(fold(badops)[:5]==(G,expected_stack,D,H,'ell')))
reject('rho-old-cache-replaced',lambda:require(r8==I(I(I(H,D),D),I(I(D,H),I(A,H)))))
reject('Q-old-cache-replaced',lambda:require(r9==Q(D,H)))
reject('EMT-gate-substitution',lambda:require(G==N(I(Ev,I(Mv,N(CADJ))))))
reject('invalid-counted-ancestor',lambda:cut('000','1',1))
assert len(left)<50000
symbol_terms=terms(json.loads(json.dumps([T,stack,DD,HH,tail])))
assert symbol_terms<50000
elapsed=time.perf_counter()-START;assert elapsed<25
report={'status':'PASS_CONVENTIONAL_SOURCE_COMMAND_EXECUTION_REVIEW','scope':'Uniform source SHIFT/MP/AX contracts and their explicitly PR bounded histories, subject exactly to each clean-scratch entry signature. Separate fetch/scheduling, proof extraction and literal machine layers are not accepted by this review.','reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'note_sha256':hashlib.sha256((HERE/'review-note-v1.txt').read_bytes()).hexdigest(),'input_pins':inputs,'raw_source_leaves':4702,'prefix_contexts':len(left),'AX_macro_instances':342,'AX_instruction_count':4498,'independently_reconstructed_other_rows':179,'dispatch_rows_checked':2,'source_body_rows_checked':4677,'symbolic_endpoint_terms':symbol_terms,'negative_controls':controls,'negative_control_count':len(controls),'elapsed_seconds':elapsed,'numeric_source_or_machine_trace_runs':0,'proof_builds':0,'prior_failed_review_runs':[]}
path=HERE/'receipt-v1.json';assert not path.exists();data=json.dumps(report,indent=2)+'\n';assert len(data.encode())<3*1024*1024;path.write_text(data,encoding='utf-8');print(data)
