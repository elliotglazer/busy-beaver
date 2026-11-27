"""Bounded source proof evidence for EFA raw decoding; no Lean build."""
from pathlib import Path
import json, hashlib
ROOT=Path(__file__).resolve().parents[2]
OUT=Path(__file__).resolve().parent
class P:
 def __init__(self):
  self.nodes=[];self.index={};self.rows=[];self.values=[];self.memo={}
  for name in ['Z','S','L','R','ADD','SUB','EXP','J']:setattr(self,name,self.t(name))
  self.I=self.t('P',self.L,self.R);self.B=self.t('P',self.Z,self.J);self.T=self.t('P',self.t('C',self.S,self.L),self.R)
 def t(self,*v):
  v=tuple(v)
  if v not in self.index:self.index[v]=len(self.nodes);self.nodes.append(v)
  return self.index[v]
 def C(self,a,b):return self.t('C',a,b)
 def pair(self,a,b):return self.t('P',a,b)
 def su(self,a,b):return self.t('SUM',a,b)
 def E(self,a,b):return self.t('E',a,b)
 def imp(self,a,b):return self.t('Imp',a,b)
 def D(self,a):return self.pair(self.L,self.pair(a,self.R))
 def axf(self,i,a,b,c):
  C,P,E,I=self.C,self.pair,self.E,self.imp
  if i==0:return E(C(C(a,b),c),C(a,C(b,c)))
  if i==1:return E(C(a,self.J),a)
  if i==2:return E(C(self.Z,a),self.Z)
  if i==3:return E(C(self.L,P(a,b)),a)
  if i==4:return E(C(self.R,P(a,b)),b)
  if i==6:return E(C(self.su(a,b),self.B),a)
  if i==7:return E(C(self.su(a,b),self.T),C(self.ADD,P(self.su(a,b),b)))
  if i==15:return I(E(c,a),I(E(c,b),E(a,b)))
  if i==16:return I(E(a,b),E(C(a,c),C(b,c)))
  if i==17:return I(E(a,b),E(C(c,a),C(c,b)))
  if i==18:return I(E(C(self.L,a),C(self.L,b)),I(E(C(self.R,a),C(self.R,b)),E(a,b)))
  if i==19:return I(E(C(a,self.B),C(b,self.B)),I(E(C(a,self.T),C(c,self.D(a))),I(E(C(c,self.D(b)),C(b,self.T)),E(a,b))))
  raise ValueError(i)
 def emit(self,row,f):
  if f in self.memo:return self.memo[f]
  assert len(self.rows)<15000
  n=len(self.rows);self.rows.append(row);self.values.append(f);self.memo[f]=n;return n
 def ax(self,i,a=None,b=None,c=None):
  a=self.Z if a is None else a;b=self.Z if b is None else b;c=self.Z if c is None else c
  return self.emit(['AX',i,a,b,c],self.axf(i,a,b,c))
 def hyp(self,a,b):return self.emit(['HYP',a,b],self.E(a,b))
 def eq(self,n):
  z=self.nodes[self.values[n]];assert z[0]=='E';return z[1:]
 def mp(self,major,minor):
  z=self.nodes[self.values[major]];assert z[0]=='Imp' and z[1]==self.values[minor]
  return self.emit(['MP',major,minor],z[2])
 def common(self,p,q):
  x,a=self.eq(p);y,b=self.eq(q);assert x==y
  return self.mp(self.mp(self.ax(15,a,b,x),p),q)
 def refl(self,a):
  p=self.ax(1,a);return self.common(p,p)
 def sym(self,p):return self.common(p,self.refl(self.eq(p)[0]))
 def trans(self,p,q):
  a,b=self.eq(p);c,e=self.eq(q);assert b==c,(self.nodes[b],self.nodes[c])
  if a==b:return q
  if c==e:return p
  return self.common(self.sym(p),q)
 def chain(self,*proofs):
  p=proofs[0]
  for q in proofs[1:]:p=self.trans(p,q)
  return p
 def left(self,p,c):
  a,b=self.eq(p);return self.mp(self.ax(16,a,b,c),p)
 def right(self,c,p):
  a,b=self.eq(p);return self.mp(self.ax(17,a,b,c),p)
 def comp(self,p,q):return self.trans(self.left(p,self.eq(q)[0]),self.right(self.eq(p)[1],q))
 def pc(self,p,q):
  a,b=self.eq(p);c,d=self.eq(q);x,y=self.pair(a,c),self.pair(b,d)
  l=self.chain(self.ax(3,a,c),p,self.sym(self.ax(3,b,d)))
  r=self.chain(self.ax(4,a,c),q,self.sym(self.ax(4,b,d)))
  return self.mp(self.mp(self.ax(18,x,y),l),r)
 def distro(self,a,b,c):
  P,C=self.pair,self.C
  lhs=C(P(a,b),c);rhs=P(C(a,c),C(b,c))
  l=self.chain(self.sym(self.ax(0,self.L,P(a,b),c)),self.left(self.ax(3,a,b),c),self.sym(self.ax(3,C(a,c),C(b,c))))
  r=self.chain(self.sym(self.ax(0,self.R,P(a,b),c)),self.left(self.ax(4,a,b),c),self.sym(self.ax(4,C(a,c),C(b,c))))
  return self.mp(self.mp(self.ax(18,lhs,rhs),l),r)
 def identity(self):
  if hasattr(self,'ji'):return self.ji
  l=self.common(self.sym(self.ax(1,self.L)),self.sym(self.ax(3,self.L,self.R)))
  r=self.common(self.sym(self.ax(1,self.R)),self.sym(self.ax(4,self.L,self.R)))
  self.ji=self.mp(self.mp(self.ax(18,self.J,self.I),l),r);return self.ji
 def rightI(self,a):return self.trans(self.sym(self.right(a,self.identity())),self.ax(1,a))
 def witness_layout(self,b,f):
  C,P=self.C,self.pair;D=self.D(f)
  erase=P(self.L,C(self.R,self.R));u=C(self.L,self.R);v=C(b,erase);w=C(self.ADD,P(u,v))
  first=self.chain(self.ax(0,self.L,self.R,D),self.right(self.L,self.ax(4,self.L,P(f,self.R))),self.ax(3,f,self.R))
  last=self.chain(self.ax(0,self.R,self.R,D),self.right(self.R,self.ax(4,self.L,P(f,self.R))),self.ax(4,f,self.R))
  er=self.chain(self.distro(self.L,C(self.R,self.R),D),self.pc(self.ax(3,self.L,P(f,self.R)),last))
  second=self.chain(self.ax(0,b,erase,D),self.right(b,er),self.rightI(b))
  result=self.chain(self.ax(0,self.ADD,P(u,v),D),self.right(self.ADD,self.distro(u,v,D)),self.right(self.ADD,self.pc(first,second)))
  assert self.eq(result)==(C(w,D),C(self.ADD,P(f,b)))
  return w,result
 def sumc(self,p,q):
  a,ap=self.eq(p);b,bp=self.eq(q);f,g=self.su(a,b),self.su(ap,bp)
  w,lf=self.witness_layout(b,f);w2,lg=self.witness_layout(b,g);assert w==w2
  base=self.chain(self.ax(6,a,b),p,self.sym(self.ax(6,ap,bp)))
  first=self.trans(self.ax(7,a,b),self.sym(lf))
  changed=self.right(self.ADD,self.pc(self.refl(g),q))
  second=self.chain(lg,changed,self.sym(self.ax(7,ap,bp)))
  return self.mp(self.mp(self.mp(self.ax(19,f,g,w),base),first),second)
 def pack(self,title,last):return {'title':title,'nodes':self.nodes,'rows':self.rows,'values':self.values,'last':last,'hypotheses':[self.values[i] for i,r in enumerate(self.rows) if r[0]=='HYP']}

def pair(a,b):s=a+b;return s*(s+1)//2+b
def unpair(n):
 from math import isqrt
 s=(isqrt(8*n+1)-1)//2;b=n-s*(s+1)//2;return s-b,b
CODES={'Z':0,'S':1,'L':5,'R':9,'ADD':13,'SUB':17,'EXP':21,'J':25}
def decode(p,n):
 assert n>=0
 if n==0:return p.Z
 if n%4==1:
  return getattr(p,next((k for k,v in CODES.items() if v==n),'Z'))
 a,b=unpair(n//4);assert a<n and b<n
 return p.t({0:'C',2:'SUM',3:'P'}[n%4],decode(p,a),decode(p,b))
def norm(p,e,rho):
 if isinstance(e,str):
  code=CODES[e] if e in CODES else rho[e];d=decode(p,code)
  return code,d,p.refl(d)
 op,x,y=e;a,at,pa=norm(p,x,rho);b,bt,pb=norm(p,y,rho)
 n=4*pair(a,b)+{'C':0,'SUM':2,'P':3}[op]
 proof={'C':p.comp,'SUM':p.sumc,'P':p.pc}[op](pa,pb)
 if op=='C' and a==b==0:proof=p.trans(proof,p.ax(2,p.Z))
 assert p.eq(proof)[1]==decode(p,n)
 return n,p.t(op,at,bt),proof

def main():
 certs=[]
 p=P();a,ap,b,bp=[p.t('V',x) for x in ['a','ap','b','bp']]
 pc=p.hyp(a,ap);qc=p.hyp(b,bp);last=p.sumc(pc,qc)
 certs.append(p.pack('uniform_SUM_congruence_two_proof_holes',last))
 tests=[(('C','Z','Z'),{}),(('SUM',('C','a','b'),('P','SUB','J')),{'a':0,'b':0}),(('P',('SUM',('C','a','Z'),'EXP'),('C','ADD','b')),{'a':29,'b':4}), (('SUM',('C','J','x'),('P','L','R')),{'x':7})]
 for e,rho in tests:
  p=P();n,sub,last=norm(p,e,rho);pack=p.pack('closed_term_normalization',last);pack.update(expression=e,environment=rho,numeric_value=n,substituted_term=sub,decoded_term=decode(p,n));certs.append(pack)
 payload={'format':'EFA303-raw-decoder-source-evidence-v1','constants':CODES,'certificates':certs,'meaning_sha256':'7c8d1171c84d1179f2846df73550b03c836ee1582586df1b7119fc709a756efe','source_only':True}
 out=OUT/'raw-decoder-evidence.json';out.write_text(json.dumps(payload,separators=(',',':'))+'\n',encoding='utf-8')
 print(json.dumps({'bytes':out.stat().st_size,'certificates':len(certs),'rows':sum(len(c['rows']) for c in certs),'nodes':sum(len(c['nodes']) for c in certs),'sha256':hashlib.sha256(out.read_bytes()).hexdigest()}))
if __name__=='__main__':main()
