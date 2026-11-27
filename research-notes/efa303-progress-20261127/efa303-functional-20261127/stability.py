"""Exact frozen-EFA1 printer: DNE for any formula from atomic DNE only.
No term evaluation, cut elimination, or C/raw consistency theorem is claimed.
Final rows use K/S/MP/GEN/instantiate/exportImp and atomic DNE.
"""
from ordinary_base import *
BOT=('falsum',)
def N(a):return I(a,BOT)
def NN(a):return N(N(a))
def Stable(a):return I(NN(a),a)
def All(i,a):return ('all',i,a)

class LogicalProof(Proof):
 def atom_dne(self,a):
  assert a[0] in ('eq','lt')
  return self.add(Stable(a),'dne',a)
 def inst(self,i,a,t):
  b=sf(a,i,t)
  return self.add(I(All(i,a),b),'instantiate',i,a,b,t)
 def export(self,i,a,b):
  assert i not in free(a)
  return self.add(I(All(i,I(a,b)),I(a,All(i,b))),'exportImp',i,a,b)
 def gen(self,i,prior):return self.add(All(i,self.rows[prior][0]),'generalize',i,prior)
 def given(self,ref,a):return self.add(a,'given',ref)

# Deduction is used only in fixed finite propositional templates, never across GEN.
def discharge(source,h):
 out=LogicalProof(); refs=[]
 for f,r,args in source.rows:
  if r=='hyp' and f==h:at=out.identity(h)
  elif r=='mp':
   minor,major=args;a=source.rows[minor][0]
   at=out.mp(refs[minor],out.mp(refs[major],out.s(h,a,f)))
  else:
   if r=='generalize':raise ValueError('GEN not allowed inside template discharge')
   copied=out.add(f,r,*args)
   at=out.mp(copied,out.k(f,h))
  refs.append(at)
 return out

def append_block(out,block):
 refs=[]
 for f,r,args in block.rows:
  if r=='given':
   (old,)=args
   assert 0<=old<len(out.rows) and out.rows[old][0]==f
   at=old
  elif r=='mp':at=out.mp(refs[args[0]],refs[args[1]])
  elif r=='generalize':at=out.gen(args[0],refs[args[1]])
  elif r=='hyp':raise ValueError('undischarged local assumption')
  else:at=out.add(f,r,*args)
  refs.append(at)
 return refs[-1]

def bottom_block():
 p=LogicalProof();n=p.hyp(NN(BOT));ident=p.identity(BOT);p.mp(ident,n)
 return discharge(p,NN(BOT))

def implication_block(a,b,stability_ref):
 # Under n:NN(A->B), a:A and bbar:Not B, refute every f:A->B.
 c=I(a,b); n=NN(c); bbar=N(b)
 p=LogicalProof(); rn=p.hyp(n);ra=p.hyp(a);rb=p.hyp(bbar);rf=p.hyp(c)
 p.mp(p.mp(ra,rf),rb)
 p=discharge(p,c)                         # n,a,bbar |- Not(A->B)
 rn=p.hyp(n);p.mp(len(p.rows)-2,rn)       # n,a,bbar |- false
 p=discharge(p,bbar)                     # n,a |- NN B
 rb=p.given(stability_ref,Stable(b));p.mp(len(p.rows)-2,rb)
 return discharge(discharge(p,a),n)      # |- NN(A->B) -> (A->B)

def all_block(i,a,stability_ref):
 c=All(i,a);n=NN(c);abar=N(a)
 p=LogicalProof();rn=p.hyp(n);ra=p.hyp(abar);rc=p.hyp(c)
 ri=p.inst(i,a,V(i)); p.mp(p.mp(rc,ri),ra)
 p=discharge(p,c)                        # n,abar |- Not(all i A)
 rn=p.hyp(n);p.mp(len(p.rows)-2,rn)       # n,abar |- false
 p=discharge(p,abar)                     # n |- NN A
 rs=p.given(stability_ref,Stable(a));p.mp(len(p.rows)-2,rs)
 p=discharge(p,n)                        # |- NN(all i A) -> A
 rg=p.gen(i,len(p.rows)-1)               # |- all i (NN(all i A)->A)
 re=p.export(i,n,a);p.mp(rg,re)          # |- NN(all i A) -> all i A
 return p

def stability(a,out=None,cache=None):
 if out is None:out=LogicalProof()
 if cache is None:cache={}
 if a in cache:return out,cache[a]
 k=a[0]
 if k in ('eq','lt'):at=out.atom_dne(a)
 elif k=='falsum':at=append_block(out,bottom_block())
 elif k=='imp':
  _,sb=stability(a[2],out,cache)
  at=append_block(out,implication_block(a[1],a[2],sb))
 elif k=='all':
  _,sa=stability(a[2],out,cache)
  at=append_block(out,all_block(a[1],a[2],sa))
 else:raise ValueError('formula')
 assert out.rows[at][0]==Stable(a)
 cache[a]=at;return out,at

def check(rows,expected=None,allow_nonatomic=False):
 # This checker is local to generation; check_stability.py is independent.
 for j,(f,r,args) in enumerate(rows):
  free(f)
  if r=='k':a,b=args;want=I(a,I(b,a))
  elif r=='s':a,b,c=args;want=I(I(a,I(b,c)),I(I(a,b),I(a,c)))
  elif r=='dne':
   (a,)=args
   if not allow_nonatomic and a[0] not in ('eq','lt'):raise ValueError('non-atomic DNE')
   want=Stable(a)
  elif r=='instantiate':
   i,a,b,t=args
   if sf(a,i,t)!=b:raise ValueError('substitution')
   want=I(All(i,a),b)
  elif r=='exportImp':
   i,a,b=args
   if i in free(a):raise ValueError('free export label')
   want=I(All(i,I(a,b)),I(a,All(i,b)))
  elif r=='generalize':
   i,k=args
   if not isinstance(i,int) or i<0 or not 0<=k<j:raise ValueError('GEN args')
   want=All(i,rows[k][0])
  elif r=='mp':
   m,n=args
   if not (0<=m<j and 0<=n<j):raise ValueError('earlier refs')
   major=rows[n][0]
   if major[0]!='imp' or major[1]!=rows[m][0]:raise ValueError('MP premise')
   want=major[2]
  else:raise ValueError('non-primitive row')
  if want!=f:raise ValueError('wrong formula')
 if expected is not None and rows[-1][0]!=expected:raise ValueError('wrong endpoint')
 return True

def formula_size(f):
 if f[0]=='falsum':return 1
 if f[0] in ('eq','lt'):return len(term_tokens(f[1]))+len(term_tokens(f[2]))+1
 if f[0]=='imp':return formula_size(f[1])+formula_size(f[2])+1
 return formula_size(f[2])+2

def primitive_fields(rows):
 check(rows);out=[len(rows)]
 tags={'k':2,'s':3,'dne':4,'instantiate':5,'exportImp':6,'mp':9,'generalize':10}
 for f,r,args in rows:
  out.append(tags[r]);out+=formula_tokens(f)
  if r in ('k','s','dne'):
   for a in args:out+=formula_tokens(a)
  elif r=='instantiate':
   i,a,b,t=args;out.append(i);out+=formula_tokens(a)+formula_tokens(b)+term_tokens(t)
  elif r=='exportImp':
   i,a,b=args;out.append(i);out+=formula_tokens(a)+formula_tokens(b)
  else:out+=list(args)
 return out

def proof_bits(rows):
 def gamma(n):
  w=bin(n+1)[2:];return '1'*len(w)+'0'+w
 return '1'+''.join(gamma(n) for n in primitive_fields(rows))

if __name__=='__main__':
 import json,hashlib
 from pathlib import Path
 directory=Path(__file__).parent
 cases=[BOT,Eq(V(0),Z),('lt',V(1000),Op('pow',S(S(Z)),V(0))),I(Eq(V(0),Z),BOT)]
 a=Eq(V(0),V(1))
 for n in range(12):
  a=All(n%3,I(Eq(V(n+7),Z),a)) if n%2 else I(All(n,Eq(V(n),V(1))),a)
  cases.append(a)
 results=[];certificate=None
 for index,a in enumerate(cases):
  p,_=stability(a);check(p.rows,Stable(a));bits=proof_bits(p.rows)
  results.append({'case':index,'formula_size':formula_size(a),'rows':len(p.rows),'bits':len(bits),'dne_atoms':sum(r=='dne' for _,r,_ in p.rows),'sha256':hashlib.sha256(bits.encode()).hexdigest()})
  if index==5:certificate={'formula':a,'rows':p.rows};(directory/'stability-sample.bits').write_text(bits+'\n',encoding='utf-8',newline='\n')
 (directory/'stability-sample.json').write_text(json.dumps(certificate,separators=(',',':'))+'\n',encoding='utf-8',newline='\n')
 receipt={'status':'PASS','scope':'exact logical DNE restriction to atoms; not raw OC','cases':results,'blocks':{'bottom':len(bottom_block().rows),'implication':len(implication_block(Eq(V(0),Z),Eq(V(1),Z),0).rows),'all':len(all_block(0,Eq(V(0),Z),0).rows)}}
 (directory/'stability-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf-8',newline='\n')
 print(json.dumps(receipt,indent=2))
