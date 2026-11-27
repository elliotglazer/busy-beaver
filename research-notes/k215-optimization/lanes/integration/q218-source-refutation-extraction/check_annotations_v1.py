"""Small annotation diagnostics only. No source/TM run or proof-tree expansion."""
from pathlib import Path
import importlib.util,json,hashlib,math,copy,time
R=Path.cwd();HERE=Path(__file__).resolve().parent
RULES=R/'lanes/k-schema/viable-alternative/packed-native-proof-q218-r00-v1.py'
assert hashlib.sha256(RULES.read_bytes()).hexdigest()=='eb9537dc55b8df6b5cf39dec79e3ffbac6cfd624803dba56b10d2159a61f9248'
spec=importlib.util.spec_from_file_location('fixed_q218_rules',RULES)
V=importlib.util.module_from_spec(spec);spec.loader.exec_module(V)
LIMIT=1<<18
peak=0

def P(a,b):
 global peak
 assert 2*(max(a.bit_length(),b.bit_length())+2)<=LIMIT,'diagnostic number cap'
 v=(a+b)*(a+b+1)//2+b;peak=max(peak,v.bit_length());return v

def I(a,b):return 4*P(a,b)
def Q(x,a):return I(a,x)+2
def E(a,b):return I(a,b)+3
def Rel(a,b):return I(a,b)+1
def neg(a):return I(a,1)
def ex(x,a):return neg(Q(x,neg(a)))
def conj(a,b):return neg(I(a,neg(b)))
def dec(n):
 k=(math.isqrt(8*n+1)-1)//2;b=n-k*(k+1)//2;return k-b,b

def stack(xs):
 w=0
 for x in reversed(xs):w=P(x,w)
 return w

def source_ax(s,A,x,y):
 t,w,d,h=s;D=d+x;H=h+y
 rs=[I(E(H,D),E(D,H)),I(Q(D,A),I(Q(D,I(A,H)),Q(D,H))),
     ex(D,E(H,D)),I(E(H,D),I(Rel(A,H),Rel(A,D))),
     I(Rel(H,D),I(E(H,A),Rel(A,D))),I(Q(D,Q(A,H)),Q(A,Q(D,H))),
     I(ex(D,Q(D,H)),H),I(I(I(H,d),D),I(I(D,H),I(A,H))),Q(d,h)]
 if A in (H,D):g=0
 else:
  u=Rel(H,D);z=E(H,D);X=Rel(z,u);Y=Rel(H,u);Z=E(u,D)
  C=ex(z,Q(u,conj(I(I(Y,Z),X),I(X,I(Y,Z)))))
  Ev=I(E(H,D),Q(A,E(H,D)));Mv=I(Rel(H,D),Q(A,Rel(H,D)))
  g=neg(I(C,I(Ev,neg(Mv))))
 for a in reversed(rs+[t]):w=P(a,w)
 return (g,w,0,0),rs

def initial():return {'rows':[V.ax(9,0,0,0,0)],'it':0,'ih':0,'L':[],'s':(0,0,0,0)}
def valid(a):
 rs=a['rows'];n=len(rs)
 assert n and all(V.row_valid(rs,i) for i in range(n))
 assert all(0<=i<n for i in [a['it'],a['ih']]+a['L'])
 t,w,d,h=a['s'];assert min(a['s'])>=0
 assert rs[a['it']][2]==t and rs[a['ih']][2]==h
 assert stack([rs[i][2] for i in a['L']])==w

def append(a,row):
 i=len(a['rows']);a['rows'].append(row);assert V.row_valid(a['rows'],i);return i

def ax(a,A,x,y):
 valid(a);t,w,d,h=a['s'];D=d+x;H=h+y
 new,values=source_ax(a['s'],A,x,y)
 mapping=[(7,H,D),(6,D,A,H),(5,D,H),(4,H,D,A),
          (3,H,D,A),(2,D,A,H),(1,D,H),(9,D,A,H,d)]
 refs=[append(a,V.ax(head,*args)) for head,*args in mapping]
 refs.append(append(a,[2,0,Q(d,h),a['ih'],0,d,0,0,0,0,0,0]))
 assert [a['rows'][i][2] for i in refs]==values
 gate=0 if A in (H,D) else append(a,V.ax(8,H,D,A))
 a['L']=refs+[a['it']]+a['L'];a['it']=gate;a['ih']=0;a['s']=new
 valid(a)

def mp(a,k):
 valid(a);t,w,d,h=a['s'];v=d+k
 if I(t,v)==h:
  ref=append(a,[1,0,v,a['ih'],a['it'],0,0,0,0,0,0,0])
  a['it']=ref;a['L']=[0]+a['L'];a['s']=(v,P(0,w),v,0)
 else:a['it']=0;a['s']=(0,w,v,0)
 a['ih']=0;valid(a)

def shift(a):
 valid(a);t,w,d,h=a['s']
 if t+h==1:
  ref=a['it'] if t==1 else a['ih'];assert a['rows'][ref][2]==1;return ref
 head,tail=dec(w);oldih=a['ih']
 if a['L']:a['ih']=a['L'].pop(0)
 else:a['ih']=0
 a['it']=oldih;a['s']=(h,tail,d,head);valid(a);return None

def main():
 started=time.perf_counter();cases=[];states=[]
 for A,x,y in [(0,0,0),(2,1,1),(3,1,0),(1,0,2)]:
  a=initial();ax(a,A,x,y);cases.append({'AX': [A,x,y],'rows':len(a['rows']),'stack':len(a['L'])})
  for _ in range(10):assert shift(a) is None
  states.append(a)
 a=initial();mp(a,0);assert a['L']==[0] and a['s']==(0,0,0,0)
 assert shift(a) is None and a['L']==[];cases.append('successful MP at numerical zero; explicit zero stack')
 a=initial();mp(a,2);assert a['s']==(0,0,2,0)
 ax(a,1,0,0);states.append(a);cases.append('arbitrary numeric d cache retained until AX')
 a=initial();assert shift(a) is None;cases.append('empty implicit-zero stack')
 # Small literal packed representation with non-final root0 and absent root1.
 a=initial();mp(a,0);rows=a['rows'];n=len(rows);root=0
 maximum=max(n,root,*(v for row in rows for v in row));width=4+n+maximum
 B=2**width;W=2**(width*(4+12*n));fields=[n,width,root,n]+sum(rows,[])
 X=sum(v*B**j for j,v in enumerate(fields));assert 0<X<W<=(X+1)**13
 assert V.unpack(X,width)==(rows,(root,n)) and V.check(X,width)==[0]
 controls=[]
 def reject(label,f):
  try:f()
  except AssertionError:controls.append(label);return
  raise AssertionError('accepted mutation '+label)
 a=initial();a['s']=(1,0,0,0);reject('forged halting top without proof',lambda:valid(a))
 a=initial();ax(a,2,1,1)
 b=copy.deepcopy(a);b['rows'][9][2]=Q(1,1);reject('GEN updated caches substituted',lambda:valid(b))
 b=copy.deepcopy(a);b['rows'][8][9]=2;reject('rho dominance guard broken',lambda:valid(b))
 b=copy.deepcopy(a);b['rows'][-1][8]=1;reject('gate freshness broken',lambda:valid(b))
 b=copy.deepcopy(a);b['L']=b['L'][1:];reject('missing stack entry',lambda:valid(b))
 b=copy.deepcopy(a);b['rows'][9][3]=9;reject('GEN forward reference',lambda:valid(b))
 bad=copy.deepcopy(rows);bad[1][3]=1;reject('MP forward reference',lambda:all_valid(bad))
 assert len(controls)==7
 result={'status':'PASS_BOUNDED_ANNOTATION_DIAGNOSTICS','cases':cases,'returned_SHIFT_steps':40,
         'negative_controls':controls,'max_constructor_bits':peak,'packed_test_bits':X.bit_length(),
         'proof_note_sha256':hashlib.sha256((HERE/'source-halt-extraction-v1.txt').read_bytes()).hexdigest(),
         'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
         'seconds':time.perf_counter()-started,
         'scope':'Small arithmetic annotation and packing cases only; no source/TM trace, successful refutation or kernel theorem.'}
 print(json.dumps(result))

def all_valid(rows):assert all(V.row_valid(rows,i) for i in range(len(rows)))
if __name__=='__main__':main()
