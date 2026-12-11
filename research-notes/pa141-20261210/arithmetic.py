"""Arithmetic program for the 141-state table. Adapted from the earlier joint register implementation.
The nonzero parameter selects an intentionally different graph for the rejection test.
See REVIEW.md for authorship, changes and licensing.
"""
N,T,W,A,D,H,X,Y,L=range(9)
def program(word,v):
 rows=[]
 def add(k,r,*s):rows.append((k,r,list(s)))
 def i(r,p=None):add('i',r,len(rows)+1 if p is None else p)
 def d(r,y,z):add('d',r,y,z)
 def j(p):add('j',0,p)
 def mv(r,*ds):
  q=len(rows);d(r,q+1,q+len(ds)+1)
  for n,t in enumerate(ds):i(t,q if n+1==len(ds) else None)
 def read(r):
  p=len(rows);d(r,p+1,p+6);d(X,p+2,p+3);i(Y,p);mv(Y,X);i(X,p);mv(Y,r)
 def pair(out=Y):
  p=len(rows);i(T);d(X,p+2,p+3);i(out,p);mv(T,X);d(X,p+1,p+6)
 def push():mv(W,X);pair(W)
 def copy(r):mv(r,T,X);mv(X,r)
 def cons():
  read(W);pair();p=len(rows)
  for _ in range(3):i(T)
  d(Y,p,p+4)
 def eq(yes,no):
  p=len(rows);d(H,p+1,p+4);d(X,p+2,p+3);j(p);j(p+5);d(X,p+5,yes)
  d(H,p+6,p+7);j(p+5);d(X,p+8,p+9);j(p+5);j(no)
 eq(10,11);add('h',-1);read(W);mv(X,H);assert len(rows)==21
 d(W,22,24);i(W);d(X,'unused',30);d(T,24,25);i(T);d(H,27,30)
 i(Y if v else T);i(A);i(T if v else L,26)
 assert len(rows)==30
 read(L);mv(X,A)
 d(A,41,'shift');d(A,42,'mp')
 assert word.endswith('GF')
 for c in word[:-2]:
  if c in 'ADHP':
   push()
   if c!='P':copy(dict(A=A,D=D,H=H)[c])
  elif c=='i':i(T)
  elif c=='R':mv(D,H)
  elif c=='C':cons()
  else:assert c=='X';read(L);mv(X,D)
 mv(A,Y,X)
 eq('mp','next')
 labels={'mp':len(rows)}
 read(L);mv(X,D);push();copy(D);cons();mv(T,X);eq(len(rows)+10,'next')
 push();copy(D);labels['next']=len(rows);j(21)
 labels['shift']=len(rows);mv(T,X);mv(H,T,X);mv(X,H);i(X,0)
 labels['unused']=len(rows);i(T if v else L);i(D);i(L if v else A,23)
 return [(k,r,[labels.get(j,j) for j in ds]) for k,r,ds in rows]
