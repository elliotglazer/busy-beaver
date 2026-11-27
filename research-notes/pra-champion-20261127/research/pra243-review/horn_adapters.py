"""Expand four archived algebra certificates to the actual eleven schemas, including the deleted unit rule.

All emitted rows are replayed by the checker in this file. PREM rows only stand for
the three explicit hypotheses of the schematic Goodstein certificate.
"""
from pathlib import Path
import json,sys,gzip,hashlib
from functools import lru_cache
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'pra243'))
import equation_checker as eq
def freeze(x):return tuple(map(freeze,x))if isinstance(x,list)else x
class Algebra:
 def __init__(self):self.nodes=[];self.ind={};self.rows=[];self.ends=[]
 def n(self,op,*xs):
  key=(op,*xs)
  if key not in self.ind:self.ind[key]=len(self.nodes);self.nodes.append(key)
  return self.ind[key]
 def const(self):
  self.z,self.s,self.l,self.r=[self.n(t)for t in ('Z','S','L','R')]
  self.I=self.n('P',self.l,self.r);self.B=self.n('P',self.z,self.I)
  self.T=self.n('P',self.C(self.s,self.l),self.r)
 def C(self,x,y):return self.n('C',x,y)
 def P(self,x,y):return self.n('P',x,y)
 def E(self,x,y):return self.n('E',x,y)
 def Imp(self,x,y):return self.n('Imp',x,y)
 def J(self,x,y):return self.n('It',x,y)
 def D(self,f):return self.P(self.l,self.P(f,self.r))
 def formula(self,k,a,b,c):
  C,P,E,U,J=self.C,self.P,self.E,self.Imp,self.J
  if k==1:return E(C(C(a,b),c),C(a,C(b,c)))
  if k==2:return E(C(self.z,a),self.z)
  if k==3:return E(C(self.l,P(a,b)),a)
  if k==4:return E(C(self.r,P(a,b)),b)
  if k==5:return E(C(J(a,b),self.B),a)
  if k==6:return E(C(J(a,b),self.T),C(b,J(a,b)))
  if k==7:return U(E(c,a),U(E(c,b),E(a,b)))
  if k==8:return U(E(a,b),E(C(a,c),C(b,c)))
  if k==9:return U(E(a,b),E(C(c,a),C(c,b)))
  if k==10:return U(E(C(self.l,a),C(self.l,b)),U(E(C(self.r,a),C(self.r,b)),E(a,b)))
  assert k==11
  return U(E(C(a,self.B),b),U(E(C(a,self.T),C(c,a)),E(a,J(b,c))))
 def add(self,row,end):
  self.rows.append(tuple(row));self.ends.append(end);return len(self.rows)-1
 @lru_cache(None)
 def ax(self,k,a,b,c):return self.add(('AX',k,a,b,c),self.formula(k,a,b,c))
 def mp(self,maj,minor):
  op,l,r=self.nodes[self.ends[maj]];assert op=='Imp' and l==self.ends[minor]
  return self.add(('MP',maj,minor),r)
 def ends2(self,i):
  op,a,b=self.nodes[self.ends[i]];assert op=='E';return a,b
 def origin(self,m,n):
  c,a=self.ends2(m);d,b=self.ends2(n);assert c==d
  return self.mp(self.mp(self.ax(7,a,b,c),m),n)
 @lru_cache(None)
 def refl(self,a):
  m=self.ax(3,a,self.z,self.z);return self.origin(m,m)
 def sym(self,m):
  a,b=self.ends2(m);return self.origin(m,self.refl(a))
 def chain(self,*ps):
  i=ps[0]
  for j in ps[1:]:i=self.origin(self.sym(i),j)
  return i
 def right(self,m,c):
  a,b=self.ends2(m);return self.mp(self.ax(8,a,b,c),m)
 def left(self,c,m):
  a,b=self.ends2(m);return self.mp(self.ax(9,a,b,c),m)
 def ext(self,a,b,lp,rp):return self.mp(self.mp(self.ax(10,a,b,self.z),lp),rp)
 @lru_cache(None)
 def leftunit(self,a):
  xs=[]
  for k,t in [(3,self.l),(4,self.r)]:
   ki=self.ax(k,self.l,self.r,self.z)
   xs.append(self.chain(self.sym(self.ax(1,t,self.I,a)),self.right(ki,a)))
  return self.ext(self.C(self.I,a),a,*xs)
 @lru_cache(None)
 def special(self):
  xs=[]
  for k,t,tail in [(3,self.l,self.ax(2,self.I,self.z,self.z)),(4,self.r,self.leftunit(self.I))]:
   cb=self.ax(k,self.z,self.I,self.z)
   xs.append(self.chain(self.sym(self.ax(1,t,self.B,self.I)),self.right(cb,self.I),tail,self.sym(cb)))
  return self.ext(self.C(self.B,self.I),self.B,*xs)
 @lru_cache(None)
 def rightunit(self,a):
  base=self.ax(5,a,self.z,self.z);j=self.J(a,self.z)
  return self.chain(self.sym(self.right(base,self.I)),self.ax(1,j,self.B,self.I),self.left(j,self.special()),base)
 def primitive(self,g,h):
  n=self.J(self.P(self.z,self.P(g,self.I)),self.P(self.C(self.s,self.l),self.P(h,self.C(self.r,self.r))))
  return n,self.C(self.C(self.l,self.r),n)
 def pack(self,xs):
  if not xs:return self.z
  return xs[0] if len(xs)==1 else self.P(xs[0],self.pack(xs[1:]))
 def proj(self,n,i):
  assert 0<=i<n
  if n==1:return self.I
  if i==0:return self.l
  return self.r if n==2 else self.C(self.proj(n-1,i-1),self.r)
 @lru_cache(None)
 def function(self,f):
  t=f[0];k=eq.arity(f)
  if t=='zero':return self.z
  if t=='succ':return self.s
  if t=='proj':return self.proj(k,f[2])
  if t=='comp':
   term=self.C(self.function(f[2]),self.pack([self.function(g)for g in f[3]]))
   return term if k else self.C(term,self.z)
  g,h=self.function(f[1]),self.function(f[2])
  if k>1:return self.primitive(g,h)[1]
  w=self.C(h,self.P(self.l,self.C(self.l,self.r)));return self.C(self.primitive(g,w)[1],self.P(self.I,self.z))
 def term(self,k,t):
  if t[0]=='var':return self.proj(k,t[1])
  f=self.function(t[1]);return self.C(f,self.pack([self.term(k,x)for x in t[2]]))if t[2]else f
 def endpoints(self,kind,cert):
  C,P,E=self.C,self.P,self.E
  if kind=='recursion-calibration':
   g,h=[self.n('parameter',k) for k in ('g','h')];v,f=self.primitive(g,h)
   return [],dict(index_preserved=E(C(self.l,v),self.l),parameter_preserved=E(C(C(self.r,self.r),v),self.r),
    state_reconstruction=E(v,self.D(f)),ordinary_recursion_base=E(C(f,self.B),g),
    ordinary_recursion_step=E(C(f,self.T),C(h,self.D(f))))
  if kind=='goodstein-calibration':
   f,g,w=[self.n('parameter',k) for k in ('F','G','W')]
   return [E(C(f,self.B),C(g,self.B)),E(C(f,self.T),C(w,self.D(f))),E(C(w,self.D(g)),C(g,self.T))],{'ordinary_goodstein_conclusion':E(f,g)}
  deriv=freeze(cert['definitions']['source_rows']);ends=eq.check(deriv)
  assert len(deriv)==(10 if kind=='goodstein-adapter' else 12)
  assert [r[0] for r in deriv[-2:]]==['GOODSTEIN','SUBST']
  # Exact final equations count(n)=n and count(n,a)=n with a specialized to zero.
  k,x,y=ends[-1];v=eq.variable(0);assert k==1 and y==v and x[0]=='app' and x[1][0]=='rec'
  assert x[2]==((v,) if kind=='goodstein-adapter' else (v,eq.zero()))
  goals={'source_line_'+str(i):E(self.term(k,x),self.term(k,y))for i,(k,x,y)in enumerate(ends)}
  q=[self.proj(4,i)for i in range(4)];F,G=[self.n('parameter',v+'_context')for v in ('F','G')]
  goals.update(context4_base=E(self.pack([self.z]+[self.proj(3,i)for i in range(3)]),self.B),
   context4_step=E(self.pack([C(self.s,q[0]),*q[1:]]),self.T),
   context4_update_F=E(self.pack([q[0],F,*q[1:]]),self.D(F)),
   context4_update_G=E(self.pack([q[0],G,*q[1:]]),self.D(G)))
  return [],goals
def replay(nodes,rows,prem,goals):
 a=Algebra();typed=[]
 for j,(op,*xs)in enumerate(nodes):
  if op=='parameter':assert len(xs)==1 and type(xs[0])is str;sort=0
  elif op in ('Z','L','R','S'):assert not xs;sort=0
  else:
   assert op in ('C','P','It','E','Imp') and len(xs)==2 and all(type(i)is int and 0<=i<j for i in xs)
   assert all(typed[i]==int(op=='Imp') for i in xs)
   sort=int(op in ('Imp','E'))
  assert a.n(op,*xs)==j;typed.append(sort)
 a.const();checked=[]
 for j,(ty,*p)in enumerate(rows):
  if ty=='PREM':assert len(p)==1 and 0<=p[0]<len(prem);f=prem[p[0]]
  elif ty=='AX':
   assert len(p)==4 and 1<=p[0]<=11 and all(type(t)is int and 0<=t<len(typed) and typed[t]==0 for t in p[1:])
   f=a.formula(*p);assert f<len(typed)
  else:
   assert ty=='MP' and len(p)==2 and all(0<=i<j for i in p)
   op,ant,f=a.nodes[checked[p[0]]];assert op=='Imp' and ant==checked[p[1]]
  checked.append(f)
 for name,(index,want)in goals.items():assert 0<=index<len(checked) and checked[index]==want,name
 return len(checked)
def build(kind):
 file=here/'historical'/('pra12-'+kind+'.json');cert=json.loads(file.read_bytes());a=Algebra();a.const();nodes=[]
 for op,*xs in cert['nodes']:
  nodes.append(a.n(op,*(xs if op=='parameter'else [nodes[i]for i in xs])))
 prem,goals=a.endpoints(kind,cert)
 assert [nodes[i]for i in cert['premises']]==prem and set(goals)==set(cert['conclusions'])
 ix=[];right=0
 for ty,*args in cert['proof']:
  if ty=='PREM':
   j,=args;cur=a.add(('PREM',j),prem[j])
  elif ty=='MP':cur=a.mp(ix[args[0]],ix[args[1]])
  else:
   assert ty=='AX';k,*params=args;x,y,z=[nodes[v]for v in params]
   if k==1:cur=a.rightunit(x);right+=1
   else:cur=a.ax(1 if k==0 else k,x,y,z)
  ix.append(cur)
 fin={}
 for n,e in goals.items():
  r=cert['conclusions'][n];assert nodes[r['formula']]==e
  fin[n]=(ix[r['line']],e)
 assert replay(a.nodes,a.rows,prem,fin)==len(a.rows)
 fail=list(a.rows);idx=next(i for i,r in enumerate(fail)if r[0]=='AX');fail[idx]=('AX',12,0,0,0)
 try:replay(a.nodes,fail,prem,fin)
 except AssertionError:pass
 else:raise AssertionError('twelfth schema unexpectedly accepted')
 out=dict(schemas=11,nodes=a.nodes,proof=a.rows,premises=prem,expected=fin)
 binary=(json.dumps(out,separators=(',',':'))+'\n').encode()
 name=here/(kind+'-h11.json.gz');name.write_bytes(gzip.compress(binary,mtime=0))
 return dict(source_rows=len(cert['proof']),old_right_id_used=right,primitive_H11_rows=len(a.rows),
  open_input_proofs=len(prem),conclusions=len(fin),source_sha256=hashlib.sha256(file.read_bytes()).hexdigest(),unpacked_output_sha256=hashlib.sha256(binary).hexdigest(),twelfth_schema_rejected=True)
if __name__=='__main__':
 data={k:build(k)for k in ('recursion-calibration','goodstein-calibration','goodstein-adapter','goodstein-parameter')}
 (here/'horn-replay.json').write_bytes((json.dumps(data,indent=2)+'\n').encode())
 print(json.dumps(data,indent=2))
