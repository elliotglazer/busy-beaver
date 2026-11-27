"""Small actual ordinary EFA1 proof-template bank.
Only K/S/reflexivity/Leibniz/MP occur. Every final row is independently checked.
This does not supply the arithmetic, SUM, or finite-definition templates.
"""
def V(i):return ('var',i)
Z=('zero',)
def S(t):return ('succ',t)
def Op(op,a,b):return (op,a,b)
def Eq(a,b):return ('eq',a,b)
def I(a,b):return ('imp',a,b)

def term_vars(t):
 if t[0]=='zero' and len(t)==1:return set()
 if t[0]=='var' and len(t)==2 and isinstance(t[1],int) and t[1]>=0:return {t[1]}
 if t[0]=='succ' and len(t)==2:return term_vars(t[1])
 if t[0] in('add','mul','pow') and len(t)==3:return term_vars(t[1])|term_vars(t[2])
 raise ValueError('term syntax')
def free(f):
 if f[0]=='falsum' and len(f)==1:return set()
 if f[0] in('eq','lt') and len(f)==3:return term_vars(f[1])|term_vars(f[2])
 if f[0]=='imp' and len(f)==3:return free(f[1])|free(f[2])
 if f[0]=='all' and len(f)==3 and isinstance(f[1],int) and f[1]>=0:return free(f[2])-{f[1]}
 raise ValueError('formula syntax')
def st(t,x,u):
 if t[0]=='zero':return t
 if t[0]=='var':return u if t[1]==x else t
 return (t[0],*(st(v,x,u) for v in t[1:]))
def sf(f,x,u):
 if f[0]=='falsum':return f
 if f[0] in('eq','lt'):return (f[0],st(f[1],x,u),st(f[2],x,u))
 if f[0]=='imp':return I(sf(f[1],x,u),sf(f[2],x,u))
 if f[0]=='all':
  y,a=f[1:]
  if y==x or x not in free(a):return f
  if y in term_vars(u):raise ValueError('capture')
  return ('all',y,sf(a,x,u))
 raise ValueError('formula')
def fresh(*ts):return max(set().union(*(term_vars(t) for t in ts)),default=-1)+1

class Proof:
 def __init__(self):self.rows=[]
 def add(self,f,rule,*args):
  self.rows.append((f,rule,args));return len(self.rows)-1
 def hyp(self,a):return self.add(a,'hyp')
 def k(self,a,b):return self.add(I(a,I(b,a)),'k',a,b)
 def s(self,a,b,c):return self.add(I(I(a,I(b,c)),I(I(a,b),I(a,c))),'s',a,b,c)
 def refl(self,t):return self.add(Eq(t,t),'reflexive',t)
 def leib(self,x,a,t,u):
  l,r=sf(a,x,t),sf(a,x,u)
  return self.add(I(Eq(t,u),I(l,r)),'leibniz',x,a,l,r,t,u)
 def mp(self,minor,major):
  a=self.rows[minor][0];imp=self.rows[major][0]
  if imp[0]!='imp' or imp[1]!=a:raise ValueError('MP construction')
  return self.add(imp[2],'mp',minor,major)
 def identity(self,a):
  k1=self.k(a,I(a,a));k2=self.k(a,a);s=self.s(a,I(a,a),a)
  return self.mp(k2,self.mp(k1,s))
def deduct(source,h):
 out=Proof();refs=[]
 for f,r,args in source.rows:
  if r=='hyp' and f==h:
   at=out.identity(h)
  elif r=='mp':
   minor,major=args;a=source.rows[minor][0]
   at=out.mp(refs[minor],out.mp(refs[major],out.s(h,a,f)))
  else:
   copied=out.add(f,r,*args)
   at=out.mp(copied,out.k(f,h))
  refs.append(at)
 return out

def symmetry(t,u):
 p=Proof();h=Eq(t,u);a=p.hyp(h);r=p.refl(t)
 l=p.leib(fresh(t,u),Eq(V(fresh(t,u)),t),t,u)
 p.mp(r,p.mp(a,l));return deduct(p,h)
def transitivity(t,u,v):
 p=Proof();h1=Eq(t,u);h2=Eq(u,v);a=p.hyp(h1);b=p.hyp(h2)
 l=p.leib(fresh(t,u,v),Eq(t,V(fresh(t,u,v))),u,v)
 p.mp(a,p.mp(b,l));return deduct(deduct(p,h2),h1)
def successor_congruence(t,u):
 p=Proof();h=Eq(t,u);a=p.hyp(h);r=p.refl(S(t))
 l=p.leib(fresh(t,u),Eq(S(t),S(V(fresh(t,u)))),t,u)
 p.mp(r,p.mp(a,l));return deduct(p,h)
def binary_congruence(op,a,b,c,d):
 if op not in('add','mul','pow'):raise ValueError('binary symbol')
 p=Proof();h1=Eq(a,b);h2=Eq(c,d);x=p.hyp(h1);y=p.hyp(h2);r=p.refl(Op(op,a,c))
 k=fresh(a,b,c,d)
 l=p.leib(k,Eq(Op(op,a,c),Op(op,V(k),c)),a,b)
 ac_bc=p.mp(r,p.mp(x,l))
 l2=p.leib(k,Eq(Op(op,a,c),Op(op,b,V(k))),c,d)
 p.mp(ac_bc,p.mp(y,l2));return deduct(deduct(p,h2),h1)

def check(rows,expected=None):
 for j,(f,r,args) in enumerate(rows):
  free(f)
  if r=='k':
   a,b=args;want=I(a,I(b,a))
  elif r=='s':
   a,b,c=args;want=I(I(a,I(b,c)),I(I(a,b),I(a,c)))
  elif r=='reflexive':
   (t,)=args;term_vars(t);want=Eq(t,t)
  elif r=='leibniz':
   x,a,l,rr,t,u=args
   if not isinstance(x,int) or x<0:raise ValueError('variable label')
   free(a);term_vars(t);term_vars(u)
   if sf(a,x,t)!=l or sf(a,x,u)!=rr:raise ValueError('Leibniz substitution')
   want=I(Eq(t,u),I(l,rr))
  elif r=='mp':
   m,n=args
   if not isinstance(m,int) or not isinstance(n,int) or min(m,n)<0 or max(m,n)>=j:raise ValueError('earlier MP')
   major=rows[n][0]
   if major[0]!='imp' or major[1]!=rows[m][0]:raise ValueError('MP premise')
   want=major[2]
  else:raise ValueError('not a final EFA1 primitive rule')
  if want!=f:raise ValueError('conclusion')
 if not rows or expected is not None and rows[-1][0]!=expected:raise ValueError('endpoint')
 return True

# PREDICATES.md ordinary prefix-token convention, for this actual primitive subset.
def term_tokens(t):
 tag={'zero':0,'var':1,'succ':2,'add':3,'mul':4,'pow':5}[t[0]]
 if tag==0:return [0]
 if tag==1:return [1,t[1]]
 return [tag]+[x for child in t[1:] for x in term_tokens(child)]
def formula_tokens(f):
 tag={'falsum':0,'eq':1,'lt':2,'imp':3,'all':4}[f[0]]
 if tag==0:return [0]
 if tag in(1,2):return [tag]+term_tokens(f[1])+term_tokens(f[2])
 if tag==3:return [3]+formula_tokens(f[1])+formula_tokens(f[2])
 return [4,f[1]]+formula_tokens(f[2])
def ordinary_fields(rows):
 check(rows);out=[len(rows)]
 for f,r,args in rows:
  out.append({'k':2,'s':3,'reflexive':7,'leibniz':8,'mp':9}[r]);out+=formula_tokens(f)
  if r in('k','s'):
   for a in args:out+=formula_tokens(a)
  elif r=='reflexive':out+=term_tokens(args[0])
  elif r=='leibniz':
   x,a,l,rr,t,u=args;out.append(x)
   for q in(a,l,rr):out+=formula_tokens(q)
   out+=term_tokens(t)+term_tokens(u)
  else:out+=list(args)
 return out
def code(rows):
 def gamma(n):
  b=bin(n+1)[2:];return '1'*len(b)+'0'+b
 return int('1'+''.join(gamma(n) for n in ordinary_fields(rows)),2)
