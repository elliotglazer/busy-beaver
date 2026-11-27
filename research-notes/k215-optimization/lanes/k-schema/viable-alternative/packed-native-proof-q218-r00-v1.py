"""Versioned Q218 twelve-field validator. Only head8 changes to accepted TEM.
R00 aliases are NOT primitive proof rows and are rejected as row tags.
Derived from the accepted bounded native format; no original file is changed.
No CALL, assumption, substitution, or arbitrary equality-rewrite proof rows.
The width is an explicit decoding witness, checked against its header field.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,random

H=Path(__file__).resolve().parent
ROOT=H.parents[2]
MAX_BITS=1<<21
MAX_ROWS=128
AX,MP,GEN=0,1,2
ARITY={1:2,2:3,3:3,4:3,5:2,6:3,7:2,8:3,9:4}

def I(a,b):
 assert a>=0 and b>=0 and 2*(max(a.bit_length(),b.bit_length())+1)+3<=MAX_BITS
 return 2*(a+b)*(a+b+1)+4*b
def Q(x,a):return I(a,x)+2
def R(a,b):return I(a,b)+1
def E(a,b):return I(a,b)+3
def N(a):return I(a,1)
def EX(x,a):return N(Q(x,N(a)))
def AND(a,b):return N(I(a,N(b)))
def CADJ(x,y):
 z=E(x,y);u=R(x,y);X=R(z,u);Y=R(x,u);Z=E(u,y)
 return EX(z,Q(u,AND(I(I(Y,Z),X),I(X,I(Y,Z)))))
def GATE(x,y,z):
 return N(I(CADJ(x,y),I(I(E(x,y),Q(z,E(x,y))),N(I(R(x,y),Q(z,R(x,y)))))))

def ax_formula(head,args):
 a,b,c,u=args
 if head==1:return I(EX(a,Q(a,b)),b)
 if head==2:return I(Q(a,Q(b,c)),Q(b,Q(a,c)))
 if head==3:return I(R(a,b),I(E(a,c),R(c,b))) # stored i,d,j
 if head==4:return I(E(a,b),I(R(c,a),R(c,b)))
 if head==5:return EX(a,E(b,a))
 if head==6:return I(Q(a,b),I(Q(a,I(b,c)),Q(a,c)))
 if head==7:return I(E(a,b),E(b,a))
 if head==8:
  assert c!=a and c!=b
  return GATE(a,b,c)
 if head==9:
  assert u<=a
  return I(I(I(c,u),a),I(I(a,c),I(b,c)))
 raise AssertionError('Unknown axiom head')

def ax(head,*args):
 assert head in ARITY and len(args)==ARITY[head]
 a=list(args)+[0]*(4-len(args))
 return [AX,head,ax_formula(head,a),0,0,0,*a,0,0]

def mp(rows,major,minor):
 # Caller supplies the expected conclusion only when constructing test rows;
 # decode the actual numeric major implication by bounded small search here.
 assert 0<=major<len(rows) and 0<=minor<len(rows)
 p=rows[major][2];a=rows[minor][2]
 # Test examples have tiny conclusions. This is not part of the checker.
 b=next(b for b in range(1000) if I(a,b)==p)
 return [MP,0,b,major,minor,0,0,0,0,0,0,0]

def gen(rows,label,prior):
 assert 0<=prior<len(rows)
 return [GEN,0,Q(label,rows[prior][2]),prior,0,label,0,0,0,0,0,0]

def row_valid(rows,i):
 r=rows[i];tag,head,f,p,q,label,a,b,c,u,z0,z1=r
 if z0 or z1:return False
 if tag==AX:
  if head not in ARITY or p or q or label:return False
  args=[a,b,c,u]
  if any(args[ARITY[head]:]):return False
  try:return f==ax_formula(head,args)
  except AssertionError:return False
 if head or a or b or c or u:return False
 if tag==MP:return label==0 and p<i and q<i and rows[p][2]==I(rows[q][2],f)
 if tag==GEN:return q==0 and p<i and f==Q(label,rows[p][2])
 return False

def pack(rows,width=None,roots=None):
 n=len(rows);assert 1<=n<=MAX_ROWS
 assert all(len(r)==12 and all(type(v)is int and v>=0 for v in r) for r in rows)
 roots=(n-1,n) if roots is None else roots
 assert len(roots)==2 and 0<=roots[0]<n and 0<=roots[1]<=n
 need=max(4,n.bit_length(),*(v.bit_length() for r in rows for v in r))
 width=need if width is None else width
 assert need<=width<=MAX_BITS and width<(1<<width)
 fields=[n,width,*roots,*[v for row in rows for v in row]]
 assert width*len(fields)<=MAX_BITS
 value=0
 for j,v in enumerate(fields):
  assert v<(1<<width)
  value|=v<<(width*j)
 return value,width

def unpack(value,width):
 assert type(value)is int and value>=0 and type(width)is int and 4<=width<=MAX_BITS
 assert value.bit_length()<=MAX_BITS
 mask=(1<<width)-1
 digit=lambda j:(value>>(width*j))&mask
 n=digit(0);stored_width=digit(1);r0=digit(2);r1=digit(3)
 assert 1<=n<=MAX_ROWS and stored_width==width and 0<=r0<n and 0<=r1<=n
 L=4+12*n;assert width*L<=MAX_BITS and value>>(width*L)==0
 rows=[[digit(4+12*i+j) for j in range(12)] for i in range(n)]
 return rows,(r0,r1)

def check(value,width):
 try:
  rows,roots=unpack(value,width)
  assert all(row_valid(rows,i) for i in range(len(rows)))
  return [rows[i][2] for i in roots if i<len(rows)]
 except (AssertionError,ValueError,IndexError,OverflowError):return None

def main():
 tests=[];maximum=0
 cases={1:(0,0),2:(0,1,0),3:(0,1,2),4:(0,1,2),5:(0,1),6:(0,0,0),7:(0,1),8:(0,0,1),9:(0,0,0,0)}
 for head,args in cases.items():
  rows=[ax(head,*args)];X,w=pack(rows);decoded,roots=unpack(X,w)
  assert decoded==rows and check(X,w)==[rows[0][2]]
  maximum=max(maximum,X.bit_length());tests.append('head'+str(head))
 # Genuine native AX/GEN/MP chain. rho8 at four zeroes has numeric value0.
 rows=[ax(9,0,0,0,0)]
 rows.append(gen(rows,0,0));rows.append(ax(6,0,0,0))
 rows.append(mp(rows,2,1));rows.append(mp(rows,3,1))
 X,w=pack(rows,roots=(3,4));assert check(X,w)==[rows[3][2],rows[4][2]]
 assert unpack(X,w)[0]==rows;tests.append('AX-GEN-MP-shared-premise-chain')
 maximum=max(maximum,X.bit_length())
 rng=random.Random(120195)
 for _ in range(100):
  rs=[ax(9,0,0,0,0)]
  for j in range(rng.randrange(1,5)):rs.append(gen(rs,rng.randrange(3),rng.randrange(len(rs))))
  v,b=pack(rs);assert unpack(v,b)[0]==rs and check(v,b)==[rs[-1][2]]
  maximum=max(maximum,v.bit_length())
 # Exact source matrix agreement, using the independently pinned source AST.
 source=ROOT/'lanes/q-machine/viable-alternative/cadj-ER-final-matrix-price.json'
 ast=next(t['formula'] for t in json.loads(source.read_text()) if t['source_sha256']=='fbe5b7a86e142590cc8bbd919bcd32a3988c914e070933fd8b815e09da9a83c4')
 def ev(t,env):
  if isinstance(t,str):return 1 if t=='F' else env[t]
  return {'I':I,'Q':Q,'R':R,'E':E}[t[0]](ev(t[1],env),ev(t[2],env))
 for a,b in [(0,0),(0,1),(1,0)]:assert CADJ(a,b)==ev(ast,{'a':a,'b':b})
 bads=[]
 def reject(name,rs,edit=None):
  v,b=pack(rs)
  if edit:v,b=edit(v,b)
  assert check(v,b) is None,name
  bads.append(name)
 copy=lambda:[r[:] for r in rows]
 rs=copy();rs[4][2]+=1;reject('wrong-MP-conclusion',rs)
 rs=copy();rs[1][3]=1;reject('forward-GEN',rs)
 rs=copy();rs[3][4]=3;reject('forward-MP',rs)
 rs=copy();rs[0][10]=1;reject('nonzero-reserved',rs)
 rs=copy();rs[0][9]=1;reject('failed-rho8-dominance',rs)
 rs=copy();rs[0][1]=10;reject('unknown-head',rs)
 rs=[ax(8,0,0,1)];rs[0][8]=0;reject('failed-GATE-freshness',rs)
 reject('incorrect-width-header',copy(),lambda v,b:(v+(1<<b),b))
 reject('nonzero-high-tail',copy(),lambda v,b:(v+(1<<(b*(4+12*len(rows)))),b))
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'PACKED_NATIVE_ROW_SMALL_TESTS_PASS',
  'implementation_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
  'individual_rule_cases':tests,'random_roundtrip_and_GEN_chains':100,'source_CADJ_matches':3,
  'negative_controls':bads,'maximum_test_packet_bits':maximum,
  'scope':'Small numeric format/rule tests only. No CALL expansion, complete compiler, weak-arithmetic kernel proof, or unbounded correctness from testing.'}
 p=H/'packed-native-proof-q218-r00-v1-tests.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
 print(json.dumps(report,indent=2))

if __name__=='__main__':main()