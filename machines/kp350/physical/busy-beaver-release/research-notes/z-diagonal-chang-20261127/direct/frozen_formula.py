from functools import cache
# A, D, H denote input scalar codes, not syntax variables; literal labels are integers.
def I(l,r):return ('I',l,r)
def Q(v,f):return ('Q',f,v)
def M(l,r):return ('M',l,r)
def E(l,r):return ('E',l,r)
def N(f):return I(f,1)
def W(f,g):return N(I(f,N(g)))
def O(f,g):return I(N(f),g)
def eqv(f,g):return W(I(f,g),I(g,f))
def ex(i,f):return N(Q(i,N(f)))
def close(xs,f):
 for x in reversed(xs):f=Q(x,f)
 return f
def bundle(items):
 out=items[-1]
 for f in reversed(items[:-1]):out=W(f,out)
 return out
def formula(mode,memonly=False,offset=0):
 lab=lambda i:(i*(i+1)//2 if memonly else i)+offset
 x,a,b,t,h,j,k=map(lab,range(1,8))
 s=('+','A',k+1)
 def eq(i,j):
  if not memonly:return E(i,j)
  return Q(k,eqv(M(k,i),M(k,j)))
 def subset(i,j):return Q(h,I(M(h,i),M(h,j)))
 def succ(i,j):return Q(t,eqv(M(t,j),O(M(t,i),eq(t,i))))
 def empty(i):return Q(t,N(M(t,i)))
 # w=a, element x, successor b, empty candidate x in its separate conjunct.
 def inductive(w):return W(ex(x,W(M(x,w),empty(x))),Q(x,I(M(x,w),ex(b,W(M(b,w),succ(x,b))))))
 inf=ex(a,inductive(a))
 trans=Q(x,I(M(x,a),subset(x,a)))
 no_self=N(ex(x,W(eq(x,a),M(x,a)))) if memonly else N(M(a,a))
 seed=ex(a,bundle([no_self,trans,inductive(a)]))
 ext=close([a,b],I(Q(t,eqv(M(t,a),M(t,b))),Q(t,eqv(M(a,t),M(b,t))) if memonly else eq(a,b)))
 deletion=close([a,b],ex(j,Q(x,eqv(M(x,j),W(M(x,a),N(eq(x,b)))))))
 anchor=ex(s,Q(x,eqv(M(x,s),O(eq(x,a),W(subset(x,a),'A')))))
 bare=ex(s,Q(x,W(I(M(x,s),'A'),I(subset(x,a),I('A',M(x,s))))))
 sets={'diagonal-fallback':[ext,inf,deletion,anchor],'diagonal-seed':[ext,seed,anchor],'diagonal-only':[ext,inf,anchor],'power':[ext,inf,bare]}[mode]
 v1=I(E('H','D'),Q('A',E('H','D')))
 v2=I(M('H','D'),Q('A',M('H','D')))
 symmetry=I(E('H','D'),E('D','H'))
 return N(I(v1,I(v2,N(W(symmetry,bundle(sets))))))
def compile_ops(tree):
 if tree in ('A','D','H'):return ['push','copy'+tree]
 if isinstance(tree,int):return ['push']+['incT']*tree
 op,l,r=tree
 if op=='+':return compile_ops(l)+['incT']*r
 return compile_ops(l)+compile_ops(r)+['cons']+['incT']*{'I':0,'M':1,'Q':2,'E':3}[op]
def check_ops(ops,expected):
 # Symbolically model the donor push/cons/copy/inc data contracts.
 t=('old',);w=[]
 for op in ops:
  if op=='push':w.append(t);t=0
  elif op=='cons':t=('i',w.pop(),t)
  elif op.startswith('copy'):assert t==0;t=op[-1]
  else:
   assert op=='incT'
   t=t+1 if isinstance(t,int) else ('+',t)
 def expr(f):
  if isinstance(f,(str,int)):return f
  op,l,r=f
  if op=='+':v=expr(l);k=r
  else:v=('i',expr(l),expr(r));k={'I':0,'M':1,'Q':2,'E':3}[op]
  for _ in range(k):v=('+',v)
  return v
 assert w==[('old',)] and t==expr(expected)
