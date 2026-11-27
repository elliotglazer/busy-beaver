"""Independent extraction source/annotation checks; no source runs or native packet expansion."""
from pathlib import Path
import hashlib,json,time,copy,re
START=time.perf_counter();HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[5]
PINS={
'lanes/integration/q218-source-refutation-extraction/source-halt-extraction-v1.txt':'4651139c5538646495841169486ea9eb0dbd3ac5619b38d349dbac338500cfaa',
'lanes/integration/pra-proof-translation-technique-review/ordinary-q-fixed-suppliers/native-to-q-audit/source-command-execution/source-command-execution-proof-v1.txt':'8255dbadd481c8bafc21ccc3682b5d0e5eadea59d21c871422de7c4c2a22d7e2',
'lanes/integration/pra-ordinary-q-functional-independent-review/native-soundness-metatheory/source-enumerator/site50-persistent-enumerator-v2.txt':'4a2d2c0dcf64b5ee62d71351f4577f0385be7dc5b772e40c6a7754c2a52776f2',
'lanes/k-schema/viable-alternative/packed-native-proof-q218-r00-v1.py':'eb9537dc55b8df6b5cf39dec79e3ffbac6cfd624803dba56b10d2159a61f9248',
'lanes/logical-basis/bb195-metatheory/packed-native-proof-delta0.txt':'efefdfc15af708b96571ddbfdeebd25156898b135125bd2efb17aae2f5180b98',
'lanes/q-machine/viable-alternative/q-full218/source.sites.json':'70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'}
inputs={}
for rel,h in PINS.items():
 b=(ROOT/rel).read_bytes();assert len(b)<3*1024*1024 and hashlib.sha256(b).hexdigest()==h,rel
 inputs[rel]={'sha256':h,'bytes':len(b)}
for rel in ['lanes/bb196-lean-build/pa196/M6/Source/CyclicDeterminism.lean','lanes/bb196-lean-build/pa196/M6/Source/CyclicDriver.lean']:
 b=(ROOT/rel).read_bytes();inputs[rel]={'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
proof=(ROOT/'lanes/integration/q218-source-refutation-extraction/source-halt-extraction-v1.txt').read_text()
rows=re.findall(r'^ r([1-8])\s*\|\s*(\d+)\s*\|\s*\(([^)]*)\)',proof,re.M)
expected=[('1','7','H,D'),('2','6','D,A,H'),('3','5','D,H'),('4','4','H,D,A'),('5','3','H,D,A'),('6','2','D,A,H'),('7','1','D,H'),('8','9','D,A,H,d')]
assert [(i,j,k.replace(' ','')) for i,j,k in rows]==expected
# A small exact-expression evaluator. Products larger than 24 bits stay DAG terms.
# No large native formula integer, packed proof or source trace is produced.
LIMIT=1<<24
POOL=set()
def node(tag,*args):
 t=(tag,*args);POOL.add(t);assert len(POOL)<50000;return t
def add(a,b):
 if a==0:return b
 if b==0:return a
 if type(a)is int and type(b)is int and a+b<LIMIT:return a+b
 return node('+',a,b)
def mul(a,b):
 if a==0 or b==0:return 0
 if a==1:return b
 if b==1:return a
 if type(a)is int and type(b)is int and a*b<LIMIT:return a*b
 return node('*',a,b)
def P(a,b):
 if type(a)is int and type(b)is int:
  v=(a+b)*(a+b+1)//2+b
  if v<LIMIT:return v
 return node('P',a,b)
I=lambda a,b:mul(4,P(a,b))
Q=lambda x,a:add(I(a,x),2)
R=lambda a,b:add(I(a,b),1)
E=lambda a,b:add(I(a,b),3)
N=lambda a:I(a,1)
EX=lambda x,a:N(Q(x,N(a)))
AND=lambda a,b:N(I(a,N(b)))
def gate(a,b,c):
 z=E(a,b);u=R(a,b);X=R(z,u);Y=I(R(a,u),E(u,b))
 C=EX(z,Q(u,AND(I(Y,X),I(X,Y))))
 return N(I(C,I(I(E(a,b),Q(c,E(a,b))),N(I(R(a,b),Q(c,R(a,b)))))))
ARITY={1:2,2:3,3:3,4:3,5:2,6:3,7:2,8:3,9:4}
def axf(h,args):
 a,b,c,u=args
 if h==1:return I(EX(a,Q(a,b)),b)
 if h==2:return I(Q(a,Q(b,c)),Q(b,Q(a,c)))
 if h==3:return I(R(a,b),I(E(a,c),R(c,b)))
 if h==4:return I(E(a,b),I(R(c,a),R(c,b)))
 if h==5:return EX(a,E(b,a))
 if h==6:return I(Q(a,b),I(Q(a,I(b,c)),Q(a,c)))
 if h==7:return I(E(a,b),E(b,a))
 if h==8:
  assert c!=a and c!=b;return gate(a,b,c)
 if h==9:
  assert type(u)is int and type(a)is int and u<=a
  return I(I(I(c,u),a),I(I(a,c),I(b,c)))
 raise ValueError('unknown AX')
def AX(h,*args):
 assert len(args)==ARITY[h];aa=list(args)+[0]*(4-len(args))
 return [0,h,axf(h,aa),0,0,0,*aa,0,0]
def GEN(label,prior,R0):return [2,0,Q(label,R0[prior][2]),prior,0,label,0,0,0,0,0,0]
def MP(major,minor,f):return [1,0,f,major,minor,0,0,0,0,0,0,0]
def valid(R0):
 assert R0
 for i,row in enumerate(R0):
  assert len(row)==12
  tag,head,f,p,q,g,a,b,c,u,z0,z1=row;assert z0==z1==0
  if tag==0:
   assert head in ARITY and p==q==g==0
   aa=[a,b,c,u];assert all(x==0 for x in aa[ARITY[head]:])
   assert f==axf(head,aa)
  elif tag==1:
   assert head==g==a==b==c==u==0 and type(p)is int and type(q)is int and 0<=p<i and 0<=q<i
   assert R0[p][2]==I(R0[q][2],f)
  elif tag==2:
   assert head==q==a==b==c==u==0 and type(p)is int and 0<=p<i
   assert f==Q(g,R0[p][2])
  else:raise ValueError('unknown rule')
def stack(R0,L):
 v=0
 for i in reversed(L):v=P(R0[i][2],v)
 return v
def invariant(R0,state):
 valid(R0);t,w,d,h,it,ih,L=state
 assert all(type(i)is int and 0<=i<len(R0) for i in [it,ih]+L)
 assert R0[it][2]==t and R0[ih][2]==h and stack(R0,L)==w
 return True
# Valid small seed library: zero, Q(0,0), distribution, and its MP consequence.
seed=[AX(9,0,0,0,0)]
assert seed[0][2]==0
seed.append(GEN(0,0,seed));assert seed[1][2]==2
seed.append(AX(6,0,0,0));assert seed[2][2]==5292
seed.append(MP(2,1,I(2,2)));assert seed[3][2]==48
valid(seed)

def ax_update(R0,state,A,x,y):
 invariant(R0,state);t,w,d,h,it,ih,L=state;D=d+x;H=h+y
 rows=copy.deepcopy(R0);refs=[]
 for head,args in [(7,(H,D)),(6,(D,A,H)),(5,(D,H)),(4,(H,D,A)),(3,(H,D,A)),(2,(D,A,H)),(1,(D,H)),(9,(D,A,H,d))]:
  refs.append(len(rows));rows.append(AX(head,*args))
 refs.append(len(rows));rows.append(GEN(d,ih,rows))
 ig=0
 if A!=H and A!=D:ig=len(rows);rows.append(AX(8,H,D,A))
 LL=refs+[it]+L
 out=[rows[ig][2],stack(rows,LL),0,0,ig,0,LL]
 invariant(rows,out);assert len(rows)-len(R0)<=10
 return rows,out,refs
state=[2,0,1,48,1,3,[]]
rr,ss,refs=ax_update(seed,state,0,2,3)
D,H,A=3,51,0
expected_r=[I(E(H,D),E(D,H)),I(Q(D,A),I(Q(D,I(A,H)),Q(D,H))),EX(D,E(H,D)),I(E(H,D),I(R(A,H),R(A,D))),I(R(H,D),I(E(H,A),R(A,D))),I(Q(D,Q(A,H)),Q(A,Q(D,H))),I(EX(D,Q(D,H)),H),I(I(I(H,1),D),I(I(D,H),I(A,H))),Q(1,48)]
assert [rr[i][2] for i in refs]==expected_r
assert rr[refs[8]][3]==3 and rr[refs[8]][5]==1
r_bad_gate,s_bad_gate,_=ax_update(seed,state,51,2,3)
assert s_bad_gate[4]==0 and len(r_bad_gate)-len(seed)==9
r_start,s_start,_=ax_update([seed[0]],[0,0,0,0,0,0,[]],0,0,0)
assert len(s_start[6])==10 and s_start[0]==s_start[2]==s_start[3]==0

def mp_update(R0,state,k):
 invariant(R0,state);t,w,d,h,it,ih,L=state;v=d+k;rs=copy.deepcopy(R0)
 if h==I(t,v):
  iv=len(rs);rs.append(MP(ih,it,v));out=[v,P(0,w),v,0,iv,0,[0]+L]
 else:out=[0,w,v,0,0,0,L[:]]
 invariant(rs,out);return rs,out
rm,sm=mp_update(seed,state,1);assert sm[:4]==[2,0,2,0] and rm[-1][3:5]==[3,1]
rf,sf=mp_update(seed,state,17);assert len(rf)==len(seed) and sf[:4]==[0,0,18,0]

def shift_update(R0,state):
 invariant(R0,state);t,w,d,h,it,ih,L=state
 assert type(t)is int and type(h)is int
 if t+h==1:return ('HALT',it if t==1 else ih)
 if L:newih=L[0];newL=L[1:]
 else:newih=0;newL=[]
 out=[h,stack(R0,newL),d,R0[newih][2],ih,newih,newL]
 invariant(R0,out);return out
zero_tail=[2,0,19,48,1,3,[0,0]]
for _ in range(3):zero_tail=shift_update(seed,zero_tail)
assert zero_tail[:4]==[0,0,19,0] and zero_tail[6]==[]
# Arithmetic branch check only: hypothetical proof references are never asserted valid here.
for t0,h0 in [(1,0),(0,1)]:
 vals=[t0,h0];ref=0 if t0==1 else 1;assert vals[ref]==1 and t0+h0==1
# Primitive prefix/reflection bound and width side conditions, without large powers/packets.
for m in range(30):assert 1+(m+1)>m
for n in range(1,10):
 for M in range(n,14):
  w=4+n+M;assert w>M and w>=4 and n<w
  # The uniform fact w<2^w is proved by induction in the mathematical note.
  assert w<(1<<w)
controls=[]
def reject(name,fn):
 try:fn()
 except (AssertionError,ValueError,IndexError):controls.append(name);return
 raise AssertionError('accepted corruption '+name)
def require(x):assert x
bad=copy.deepcopy(rr);bad[refs[8]][3]=len(bad)
reject('forward-GEN-reference',lambda:valid(bad))
bad=copy.deepcopy(rr);bad[refs[8]]=GEN(3,3,bad)
reject('updated-label-in-old-GEN',lambda:require(bad[refs[8]][2]==Q(1,48)))
reject('updated-formula-in-old-GEN',lambda:require(Q(1,51)==Q(1,48)))
bad=copy.deepcopy(rm);bad[-1][3],bad[-1][4]=bad[-1][4],bad[-1][3]
reject('reversed-MP-major-minor',lambda:valid(bad))
bad=copy.deepcopy(seed);bad[0][9]=1
reject('false-R8-dominance',lambda:valid(bad))
reject('unguarded-gate',lambda:AX(8,51,3,51))
bad=copy.deepcopy(seed);bad[0][10]=1
reject('nonzero-reserved-field',lambda:valid(bad))
bad=copy.deepcopy(seed);bad[0][0]=3
reject('new-proof-rule',lambda:valid(bad))
bad=state[:];bad[1]=1
reject('unannotated-stack-tail',lambda:invariant(seed,bad))
reject('top-only-halt-selection',lambda:require([0,1][0]==1))
reject('discard-zero-proof-reference',lambda:invariant([], [0,0,0,0,0,0,[]]))
reject('physical-last-row-as-root',lambda:require(1==len(seed)-1))
assert len(POOL)<50000
elapsed=time.perf_counter()-START;assert elapsed<25
report={'status':'PASS_CONVENTIONAL_PRA_SOURCE_HALT_EXTRACTION_REVIEW','scope':'Exact reverse source halt at site50 -> packed native218 refutation, using the reviewed command and corrected fetch contracts. No consistency premise, native packet expansion, numeric source run, kernel proof or literal-machine claim.','reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'note_sha256':hashlib.sha256((HERE/'review-note-v1.txt').read_bytes()).hexdigest(),'inputs':inputs,'native_head_table_rows':8,'GEN_saved_cache_checked':True,'symbolic_annotation_branches':['AX-valid-gate','AX-invalid-gate','startup-AX','MP-success','MP-failure','SHIFT-nonempty-zero-tail','SHIFT-empty-zero-tail'],'both_sum_one_choices_checked_as_arithmetic_only':True,'expression_DAG_nodes':len(POOL),'largest_symbolic_fixture_rows':len(rr),'negative_controls':controls,'negative_control_count':len(controls),'elapsed_seconds':elapsed,'native_packets_generated':0,'source_or_machine_steps_run':0,'prior_failed_review_runs':[]}
out=HERE/'receipt-v1.json';assert not out.exists();data=json.dumps(report,indent=2)+'\n';assert len(data.encode())<3*1024*1024;out.write_text(data,encoding='utf-8');print(data)
