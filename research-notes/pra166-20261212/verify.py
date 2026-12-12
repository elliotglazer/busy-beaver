"""Finite controller and formula check. Python 3.10+. Run with assertions enabled.
The program, engine, startup and controller exploration routines modify those in
research-notes/pa141-20261210/{arithmetic.py,check141.py} in elliotglazer/busy-beaver.
See proof.md and the accompanying license notices for upstream credits.
"""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import json
assert __debug__
HERE=Path(__file__).resolve().parent
n=166
pin='43a8e40aaab5158dcbe42dd98e39d6e69b91e5bb90b0dea20c6765aad6b2baa3'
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

def engine(t):
 a={2:((1,1,4),(0,-1,41)),3:((0,1,27),(1,-1,4)),4:((0,1,7),(0,1,6)),
    5:((1,1,26),(1,-1,2)),6:((0,1,5),(1,-1,6)),7:((0,1,3),(1,1,7)),
    41:((1,-1,2),(1,-1,41))}
 for q in [*range(8,17),*range(17,26)]:a[q]=((0,-1,{8:41,17:3}.get(q,q-1)),(1,-1,q))
 for q,arms in a.items():assert tuple(t[q,b]for b in (0,1))==arms
 for q in (26,27):assert t[q,1]==(1,1,q)
def startup(t):
 q=x=0;s=set();used=set();starts=[]
 for i in range(11832):
  if q==0:starts.append((i,x))
  b=int(x in s);used.add((q,b));w,d,q=t[q,b]
  (s.add if w else s.discard)(x);x+=d
 assert (x,q)==(-8,57)
 ext='1'*19+'00'+''.join('1'*(a+1)+'0'for a in (9,0,3,0,0,0,0,0))
 assert s==set(range(x-39,x))|set(range(x+2,x+8))|{x-40-j for j,b in enumerate(ext)if b=='1'}
 return sum((x-39+i in s)<<i for i in range(48)),used,starts
def verify(t,G):
 assert [(k,v)for k,v in t.items()if v[2]==141]==[((71,0),(0,-1,141))]
 R={0}
 for _ in range(len(t)//2):R.update([r for (q,b),(w,d,r)in t.items()if q in R])
 assert R=={q for q,b in t}|{141}
 engine(t);z,cold,starts=startup(t)
 hot=set();cost=[];early=0;origin=Counter()
 def move(q,x,a,back):
  nonlocal early
  for n in range(1,513):
   b=(a>>x)&1;hot.add((q,b))
   if q==0:origin[b,(a>>(x+1))&1]+=1
   w,d,q=t[q,b];a^=(w^b)<<x;x+=d
   assert 0<=x<48
   if ((q,x)==(57,39))if back else(q==141 or x==0):
    cost.append(n);return q,a
   if not back and (q,x)==(57,39):early+=1
  raise AssertionError('window timeout')
 def strip(i):
  for _ in range(len(G)):
   assert 0<=i<len(G)
   if G[i][0]!='j':return i
   i=G[i][2][0]
  raise AssertionError('jump cycle')
 for i in range(len(G)):strip(i)
 perm=[None,2,0,4,5,6,7,1,3]
 Q=[(21,z)];seen=set(Q);ops=Counter()
 for i,a in Q:
  op,r,ds=G[i];ops[op]+=1
  q,b=move(57,39,a,False)
  if op=='h':assert q==141 and not ds;continue
  assert op in ('i','d') and len(ds)==1+(op=='d') and 0<r<9
  assert b&1 and q==(9 if op=='i'else 18)+perm[r],(i,q,r)
  for j,k in enumerate(ds):
   _,c=move(26+j,0,b,True);item=strip(k),c
   if item not in seen:Q.append(item);seen.add(item)
   assert len(Q)<16384
 assert {i for i,a in Q}=={i for i,(o,r,d) in enumerate(G)if o!='j'}
 assert ops['h']==1
 return len(Q),ops,len(cost)-len(Q),max(cost),sum(cost),early,len(cold),starts,len(hot),origin

def parse(blob):
 t={}
 for ln in blob.decode('ascii').splitlines():
  q,b,w,d,s=ln.split()
  q,b,w,s=map(int,(q,b,w,s))
  assert q>=0 and b in (0,1) and w in (0,1) and d in 'LR' and len(d)==1 and s>=0 and (q,b)not in t
  t[q,b]=(w,1 if d=='R' else -1,s)
 assert all((q,1-b) in t for q,b in t)
 return t

def bind():
 raw=(HERE/'machine.tm').read_bytes()
 assert sha256(raw).hexdigest()==pin
 t=parse(raw)
 assert {q for q,b in t}==set(range(n))
 m={int(k):v for k,v in json.loads((HERE/'map.json').read_text()).items()}
 assert m[0]==0 and m[141]==n and set(m.values())==set(range(n+1))
 s=parse((HERE/'sparse.tm').read_bytes())
 assert set(m)=={q for q,b in s}|{141} and (141,0) not in s
 for (q,b),(w,d,r) in s.items():
  assert m[q]<n and t[m[q],b]==(w,d,m[r])
 return s

def formula(plan):
 l=plan['layout']; order=l['order']; o=l['ori']; p=l['prm']
 assert sorted(order)==list(range(12)) and (order[-1]==11 or 1<=order[-1]<=5) and len(o)==len(p)==12
 assert l['mode'] in (0,1)
 S,L,R=l['S'],l['L'],l['R']
 pair,it,eq=l['pair'],l['it'],l['eq']
 comp,flip,opening,Z=[l.get(k,0)for k in ('comp','flip','opening','Z')]
 tags=[comp,pair,it]
 assert sorted(k%3 for k in tags)==[0,1,2] and sum(tags)==6 and eq in (1,2)
 assert sorted([Z,S,L,R])==[0,1,2,max(tags)] and opening in (0,1,2)
 coend=l.get('coend',0)
 assert coend in (0,1) and any(o[k]==coend for k in ((2,3) if opening else (2,3,4))) and o[6]==0
 def I(x,y):return ('I',x,y)
 def plus(x,a):
  for i in range(a):x=('s',x)
  return x
 def C(x,y):return plus(I(y,x) if flip&1 else I(x,y),comp)
 def P(x,y):return plus(I(y,x) if flip&2 else I(x,y),pair)
 def J(x,y):return plus(I(y,x) if flip&4 else I(x,y),it)
 def E(x,y):return plus(I(x,y),eq)
 base=[P(L,R),L,R][opening]
 def B0(x):return C(x,base) if opening else x
 B=P(Z,base);U=P(C(S,L),R)
 def row(k):
  a,b,c=['DHA','DAH','HDA','HAD','ADH','AHD'][p[k]]
  if k==11:
   a,b=[(Z,S),(Z,L),(Z,R),(L,R),(S,L),(S,R),(Z,C(S,a)),(a,C(S,a)),(L,C(S,a)),(R,C(S,a))][l['contradiction']]
   return I(E(b,a) if o[k]&1 else E(a,b),1)
  seq=[
   [(C(C(a,b),c),C(a,C(b,c)))],
   [(C(Z,a),Z)],
   [(C(L,P(a,b)),a)],
   [(C(R,P(a,b)),b)],
   [(C(J(a,b),B),B0(a))],
   [(C(J(a,b),U),C(b,J(a,b)))],
   [(a,c),(b,c),(a,b)] if coend else [(c,a),(c,b),(a,b)],
   [(a,b),(C(a,c),C(b,c))],
   [(a,b),(C(c,a),C(c,b))],
   [(C(L,a),b),(C(R,a),c),(a,P(b,c))] if l['mode'] else [(C(L,a),C(L,b)),(C(R,a),C(R,b)),(a,b)],
   [(C(a,B),B0(b)),(C(a,U),C(c,a)),(a,J(b,c))],
  ][k]
  fs=[E(y,x) if o[k]>>i&1 else E(x,y) for i,(x,y) in enumerate(seq)]
  if len(fs)==3 and o[k]&8:fs[0],fs[1]=fs[1],fs[0]
  val=fs.pop()
  while fs:val=I(fs.pop(),val)
  return val
 def raw(s):
  t='old';stack=[]
  for a in s:
   if a in 'ADHP':stack.append(t); t=0 if a=='P' else a
   elif a=='C':t=I(stack.pop(),t)
   else:
    assert a=='i'
    t=t+1 if type(t)==int else plus(t,1)
  assert stack[0]=='old'
  return stack[1:]+[t]
 w=plan['word'];v=w
 if w[:2]=='RX'and w[2]in 'AHP' and w[3]=='X':v='RXX'+w[2]+w[4:]
 assert v[:3]=='RXX' and v[-2:]=='GF' and raw(v[3:-2])==[row(k)for k in order]
 def calc(x):
  if type(x)==int:return x
  if type(x)==str:return 0
  if x[0]=='s':return calc(x[1])+1
  a,b=map(calc,x[1:]);return 3*((a+b)*(a+b+1)//2+a)+3
 bridge=row(11)
 return w,calc(bridge[1]),calc(bridge)

def main():
 t=bind()
 w,F,V=formula(json.loads((HERE/'plan.json').read_text()))
 G=program(w,0)
 count,ops,legs,maxleg,total,early,ncold,starts,nhot,origin=verify(t,G)
 receipt=dict(sha256=pin,n=n,goal=F,bridge=V,symbols=len(w),histogram=Counter(w),register_rows=len(G),pairs=count,instructions=ops,continuing=legs,maxleg=maxleg,window_moves=total,outward_root_passages=early,cold_arms=ncold,hot_arms=nhot)
 for k in [(0,0),(0,1),(1,0),(1,1),(2,0),(16,0),(25,1),(26,0),(27,0),(57,1),(69,0),(70,0),(71,0),(140,1)]:
  try:verify(t|{k:(k[1],1,k[0])},G)
  except (AssertionError,KeyError):continue
  raise ValueError(k)
 try:verify(t,program(w,1))
 except AssertionError:pass
 else:raise ValueError('wrong program accepted')
 print(json.dumps(receipt,indent=2))
if __name__=='__main__':main()
