"""Check exact bounded grammar and substitution side conditions of reverse matrices.
This is a syntax check, not an ordinary proof checker or semantic certificate.
Run from this folder; it imports only the frozen adjacent review's syntax helpers.
"""
from pathlib import Path
import importlib.util, json, hashlib
P=Path(__file__).resolve().parent
E=P.parent/'efa303-independent-20261127'/'ordinary_equality_templates.py'
spec=importlib.util.spec_from_file_location('ordinary_equalities',E)
eq=importlib.util.module_from_spec(spec);spec.loader.exec_module(eq)
V,Z,S,Op,I=eq.V,eq.Z,eq.S,eq.Op,eq.I
F=('falsum',)
def add(a,b):return Op('add',a,b)
def mul(a,b):return Op('mul',a,b)
def pw(a):return Op('pow',S(S(Z)),a)
def lt(a,b):return ('lt',a,b)
def le(a,b):return lt(a,S(b))
def equal(a,b):return ('eq',a,b)
def neg(a):return I(a,F)
def conj(*items):
 if not items:return I(F,F)
 out=items[-1]
 for a in reversed(items[:-1]):out=neg(I(a,neg(out)))
 return out
def disj(a,b):return I(neg(a),b)
def All(v,a):return ('all',v,a)
def ba(v,t,a):return All(v,I(le(V(v),t),a))
def bs(v,t,a):return All(v,I(lt(V(v),t),a))
def ex(v,t,a,strict=False):return neg((bs if strict else ba)(v,t,neg(a)))
class Fresh:
 def __init__(self):self.n=100
 def one(self):self.n+=1;return self.n
 def many(self,k):return [self.one() for _ in range(k)]
fresh=Fresh()
def pi(a,b):return add(mul(S(add(a,b)),S(add(a,b))),b)
def tri(s,t):return conj(le(t,mul(s,S(s))),equal(mul(S(S(Z)),t),mul(s,S(s))))
def pair(a,b,c):
 t=fresh.one();return ex(t,mul(add(a,b),S(add(a,b))),conj(tri(add(a,b),V(t)),equal(c,add(V(t),b))))
def dig(m,c,i,d):
 q,r=fresh.many(2);si=pw(mul(m,i));sj=pw(mul(m,S(i)))
 return conj(lt(d,pw(m)),ex(q,c,ex(r,si,equal(c,add(add(mul(V(q),sj),mul(d,si)),V(r))),True)))
def bounded(a):
 if a[0] in ('falsum','eq','lt'):eq.free(a);return True
 if a[0]=='imp':return bounded(a[1]) and bounded(a[2])
 if a[0]=='all':
  v,b=a[1:]
  if b[0]!='imp' or b[1][0]!='lt' or b[1][1]!=V(v):return False
  if v in eq.term_vars(b[1][2]):return False
  return bounded(b[2])
 return False
def nodes(a):
 if not isinstance(a,tuple):return 0
 return 1+sum(nodes(x) for x in a[1:])
def quantifiers(a):
 if not isinstance(a,tuple):return 0
 return int(a[0]=='all')+sum(quantifiers(x) for x in a[1:])
class Graph:
 def __init__(self,kind,left=None,right=None):
  self.kind,self.left,self.right=kind,left,right
  self.x,self.y=fresh.many(2);x,y=V(self.x),V(self.y)
  if kind=='zero':self.bound=Z;body=equal(y,Z)
  elif kind=='succ':self.bound=S(x);body=equal(y,S(x))
  elif kind=='exp':self.bound=pw(x);body=equal(y,pw(x))
  elif kind=='id':self.bound=x;body=equal(y,x)
  elif kind=='comp':
   self.bound=left.B(right.B(x));v=fresh.one()
   body=ex(v,right.B(x),conj(right.G(x,V(v)),left.G(V(v),y)))
  elif kind=='pair':
   self.bound=pi(left.B(x),right.B(x));u,v=fresh.many(2)
   body=ex(u,left.B(x),ex(v,right.B(x),conj(left.G(x,V(u)),right.G(x,V(v)),pair(V(u),V(v),y))))
  elif kind=='sum':
   self.bound=add(left.B(x),mul(x,right.B(pi(x,x))))
   n,z=fresh.many(2)
   body=ex(n,x,ex(z,x,conj(pair(V(n),V(z),x),sumgraph(left,right,V(n),V(z),y))))
  else:raise ValueError(kind)
  self.formula=conj(le(y,self.bound),body)
  assert bounded(self.formula)
  assert eq.free(self.formula)<={self.x,self.y}
 def B(self,x):return eq.st(self.bound,self.x,x)
 def G(self,x,y):return eq.sf(eq.sf(self.formula,self.x,x),self.y,y)
def sumterms(a,b,n,x):
 q=pi(n,x);aa=a.B(x);d=b.B(q);t=add(aa,mul(n,d));m=S(t)
 return q,aa,d,t,m,pw(m),pw(mul(m,S(n)))
def prefix(a,b,n,x,j,c):
 q,aa,d,t,m,bb,r=sumterms(a,b,n,x)
 u=fresh.one();init=ex(u,aa,conj(a.G(x,V(u)),dig(m,c,Z,V(u))))
 i,u=fresh.many(2)
 growth=ba(i,j,ex(u,bb,conj(dig(m,c,V(i),V(u)),le(V(u),add(aa,mul(V(i),d)))),True))
 i,u,v,p,z=fresh.many(5)
 rec=bs(i,j,ex(u,bb,ex(v,bb,ex(p,q,ex(z,d,conj(
  dig(m,c,V(i),V(u)),dig(m,c,S(V(i)),V(v)),pair(V(i),x,V(p)),
  b.G(V(p),V(z)),equal(V(v),add(V(u),V(z)))))),True),True))
 return conj(lt(c,pw(mul(m,S(j)))),init,growth,rec)
def sumgraph(a,b,n,x,y):
 q,aa,d,t,m,bb,r=sumterms(a,b,n,x);c=fresh.one()
 return conj(le(y,t),ex(c,r,conj(prefix(a,b,n,x,n,V(c)),dig(m,V(c),n,y)),True))
def theta(a,b):
 n,x,j,c=fresh.many(4);r=sumterms(a,b,V(n),V(x))[-1]
 return j,I(le(V(j),V(n)),ex(c,r,prefix(a,b,V(n),V(x),V(j),V(c)),True))
def eta(a,b):
 n,np,x,j,k,c,cp,i,u,v=fresh.many(10)
 m,bb=sumterms(a,b,V(n),V(x))[4:6]
 mp,bp=sumterms(a,b,V(np),V(x))[4:6]
 body=I(conj(le(V(i),V(j)),le(V(i),V(k))),bs(u,bb,bs(v,bp,
  I(conj(dig(m,V(c),V(i),V(u)),dig(mp,V(cp),V(i),V(v))),equal(V(u),V(v))))))
 return i,body
def phi(a,b):
 n,x,t,u,v=fresh.many(5)
 body=ba(t,pi(V(n),V(x)),ba(u,a.B(V(t)),ba(v,b.B(V(t)),
  I(conj(pair(V(n),V(x),V(t)),a.G(V(t),V(u)),b.G(V(t),V(v))),equal(V(u),V(v))))))
 return n,body
def check_matrix(name,v,a):
 assert bounded(a),name
 base=eq.sf(a,v,Z);step=eq.sf(a,v,S(V(v)))
 assert bounded(base) and bounded(step),name
 return {'name':name,'nodes':nodes(a),'quantifiers':quantifiers(a),
         'free_labels':sorted(eq.free(a)),'induction_label':v,
         'base_nodes':nodes(base),'successor_nodes':nodes(step)}
def run():
 z=Graph('zero');s=Graph('succ');e=Graph('exp');j=Graph('id')
 c=Graph('comp',e,s);p=Graph('pair',s,e);u=Graph('sum',s,e)
 nested=Graph('sum',c,u)
 fixtures=[(z,z),(s,e),(c,p),(u,nested)]
 results=[]
 for ix,(a,b) in enumerate(fixtures):
  for name,matrix in [('theta',theta),('eta',eta),('phi',phi)]:
   v,f=matrix(a,b);results.append(check_matrix(str(ix)+':'+name,v,f))
 rejects=0
 for bad in [All(1,equal(V(1),Z)),ba(1,V(1),equal(V(1),Z)),All(1,I(equal(V(1),Z),F))]:
  assert not bounded(bad);rejects+=1
 try:eq.sf(All(2,equal(V(1),V(2))),1,V(2))
 except ValueError:rejects+=1
 else:raise AssertionError('capture accepted')
 return {'status':'PASS','scope':'bounded grammar and literal induction substitutions only',
         'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
         'syntax_helper_sha256':hashlib.sha256(E.read_bytes()).hexdigest(),
         'graph_packets':8,'matrices':results,'negative_controls':rejects,
         'max_label':fresh.n}
if __name__=='__main__':
 result=run();out=P/'scheme-matrix-checks.json';out.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
 print(json.dumps(result,indent=2))
