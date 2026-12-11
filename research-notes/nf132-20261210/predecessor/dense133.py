"""Standalone arithmetic compiler and finite controller certificate. Needs machine.tm."""
from pathlib import Path
from collections import deque,Counter
import json
if not __debug__:raise SystemExit('Assertions required')
D=Path(__file__).resolve().parent
N=133
R,S,L,C,T,B,O,W=range(8)
order=(O,T,R,B,C,L,S,W)
H=1976
G={H:None}
def inc(i,r,n):assert i not in G;G[i]=('+',r,(n,))
def dec(i,r,p,z):assert i not in G;G[i]=('-',r,(p,z))
def move(i,r,d,n):
 dec(i,r,i+1,n);inc(i+1,d,i)
def dup(i,r,d,e,n):
 dec(i,r,i+1,n);inc(i+1,d,i+2);inc(i+2,e,i)
def unpair(i,r,n):
 dec(i,r,i+1,i+6);dec(i+1,L,i+2,i+3);inc(i+2,O,i)
 move(i+3,O,L,i+5);inc(i+5,L,i);move(i+6,O,r,n)
def field(i,r,d,n):
 unpair(i,r,i+8);move(i+8,L,d,n)
def pair(i,d,twice,n):
 inc(i,T,i+1);dec(i+1,L,i+2,i+3);inc(i+2,O,i)
 move(i+3,T,L,i+5);dec(i+5,L,i+1,i+7)
 if twice:dup(i+7,O,d,d,n)
 else:move(i+7,O,d,n)
def push(i,d,n):
 move(i,S,L,i+2);pair(i+2,S,False,i+11 if d!=None else n)
 if d!=None:
  dup(i+11,d,L,T,i+14);move(i+14,L,d,n)
def star(i,n):unpair(i,S,i+8);pair(i+8,T,True,n)
# The hidden bottom uses the same Cantor pair as push.
dec(0,S,1,2);inc(1,O,3002);move(3002,O,S,8);dec(2,T,2,3);inc(3,T,4);dec(4,C,5,10001);inc(5,W,3)
pair(10001,S,False,8)
field(8,W,R,18);field(18,W,B,28);dec(28,R,29,1971);dec(29,R,2000,1909);dec(3000,R,1800,1909);inc(1800,C,30)
# T is the top. Here implication is odd and relation atoms are even.
terms=['ZCCB*+**+BCB*+**AB**ZC*+B*AC***', 'AB*AC*BC***+', 'ZZC*+*A*C*', 'BC*ZC*+B*A*A**+', 'Z+B*A*C*BZC*+*AC***', 'AB*AC*BC**+*+']
assert terms==(D/'word.txt').read_text().split()
assert ''.join(terms).count('!')==0
i=30;entries=[]
for row in terms:
 entries.append(i);d=0
 for sym in row:
  if sym in 'ABCZ':
   n=i+(11 if sym=='Z' else 16);push(i,dict(A=R,B=B,C=C,Z=None)[sym],n);d+=1
  elif sym=='!':n=i+10;field(i,W,B,n)
  elif sym=='*':assert d>=2;n=i+18;star(i,n);d-=1
  else:assert sym=='+' and d>=1;n=i+1;inc(i,T,n)
  i=n
 assert d==1
assert i==1497
G={p:(v[0],v[1],tuple(3000 if j==i else j for j in v[2])) if v else v for p,v in G.items()}
push(1909,B,1925);star(1925,1944)
dec(1943,T,1944,1951);dec(1944,C,1943,1946)
move(1946,B,C,1948);dec(1948,T,1944,1951)
dec(1949,C,29,1971);move(1951,B,T,1949)
push(2000,None,2011);push(2011,C,2027);star(2027,2045);inc(2045,T,1800)
# Detect exactly cache 2. All three tests have different failure targets in the window.
dec(1971,C,1972,1977);dec(1972,C,1973,1977);dec(1973,C,1977,H)
dec(1977,C,1977,1978);unpair(1978,S,1986);move(1986,L,C,0)
assert all(j in G for x in G.values()if x for j in x[2])
def read():
 t={}
 for l in (D/'machine.tm').read_text().splitlines():
  q,b,w,d,z=l.split()
  assert (int(q),int(b)) not in t and d in ('L','R') and w in ('0','1')
  t[int(q),int(b)]=int(w),{'L':-1,'R':1}[d],int(z)
 assert set(t)=={(q,b)for q in range(N)for b in (0,1)}
 assert all(0<=z<=N for w,d,z in t.values())
 assert [k for k,v in t.items() if v[2]==N]==[(44,0)]
 reach={0}
 for i in range(N):
  reach.update(z for (q,b),(_,_,z) in t.items() if q in reach)
 assert reach==set(range(N+1))
 return t
def engine(t):
 durations=[]
 for q in [47,*range(7,25)]:assert t[q,1]==(1,-1,q)
 for q in [6,25,26]:assert t[q,1]==(1,1,q)
 for q in range(7,25):assert t[q,0]==(0,-1,{7:47,16:3}.get(q,q-1))
 for q,j,x,k,h,y in [(47,0,'0',2,-1,'1'),(2,0,'11',47,-1,'01'),
   (6,0,'00',26,2,'00'),(6,0,'01',6,1,'01'),(3,1,'01',6,2,'01'),
   (3,1,'11',5,2,'10'),(2,1,'001',5,3,'010'),(5,1,'01',5,2,'10'),
   (5,1,'001',5,3,'010'),(5,1,'0001',25,3,'0011')]:
  u=list(map(int,x))
  for n in range(1,16):
   assert 0<=j<len(u)
   u[j],mv,q=t[q,u[j]];j+=mv
   if q==k and j==h and u==list(map(int,y)):break
  else:raise AssertionError(x)
  durations.append(n)
 return durations
def word(x):return ''.join('10'[x>>i&1]for i in range(39,-1,-1))+'1000101011'
def boot(t):
 mark=set();h=q=0;used=set()
 for i in range(430129):
  if i in (311720,430128):
   v,p,a=([49,0,9,0,30,0,0],345,3158) if i==311720 else ([0,0,9,0,30,0,49],443,598)
   right=word(a)+'001'
   left='1'*p+'00'+''.join('1'*(k+1)+'0'for k in v)
   assert (q,h)==(128,-10)
   assert mark=={j-49-len(left)for j,b in enumerate(left[::-1]+right)if b=='1'}
   if i==311720:cold=used.copy()
   else:break
  bit=int(h in mark);used.add((q,bit));w,mv,q=t[q,bit]
  (mark.add if w else mark.discard)(h);h+=mv
 return word(3158),cold
def masks():
 # The launch enters the O to S loop inside the first header.
 may={2009:frozenset([O,R,C])};todo=[2009]
 while todo:
  pc=todo.pop()
  if pc==H:continue
  s,r,targets=G[pc];p=may[pc]
  for b,j in enumerate(targets):
   if s=='-' and b==0 and r not in p:continue
   e=p|{r} if s=='+' else (p-{r} if b else p)
   if j not in may or not (e<=may[j]):
    may[j]=may.get(j,frozenset())|e;todo.append(j)
 return may
def simulate(t,cells):
 may=masks();used=set();stats=Counter()
 todo=deque([(128,39,cells,2009,frozenset([O,R,C]))]);seen=set();cover=set();longest=0
 while todo:
  q,j,word,pc,possible=todo.popleft();x=list(map(int,word));assert may[pc]>=possible,(pc,possible)
  # Re-open to the weaker inductive precondition. Retain predecessor
  # postcondition only to justify an interposed dummy zero.
  stats['phases']+=1;events=0
  while True:
   while q!=N and j!=-1:
    assert 0<=j<50 and events<2000,(q,j,pc,word)
    used.add((q,x[j]));x[j],d,q=t[q,x[j]];j+=d;events+=1
   if q==N:
    assert pc==H;stats['halt']+=1;break
   assert x[0]==1 and (8<=q<=15 or 17<=q<=24),(q,pc)
   k='+' if q<=15 else '-';slot=q-(8 if k=='+' else 17);r=order[slot]
   stats['gates']+=1
   if pc==H or G[pc][:2]!=(k,r):
    assert (pc!=H or r==R) and k=='-' and r not in possible,(pc,q,k,r,possible)
    assert r in (L,O),(r,pc);stats['dummy']+=1;q=26;j=0;continue
   key=pc,tuple(x)
   if key in seen:break
   seen.add(key);cover.add(pc)
   for b,target in enumerate(G[pc][2]):
    if k=='-' and b==0 and r not in may[pc]:continue
    p=may[pc]|{r} if k=='+' else (may[pc]-{r} if b else may[pc])
    todo.append((25+b,0,tuple(x),target,p))
   break
  longest=max(longest,events)
  assert events>0
 assert stats['halt']==1 and set(may)==cover|{H},(stats,len(cover),len(may))
 return dict(tokens=len(seen),covered=len(cover),arithmetic=len(G)-1,longest=longest,**stats),used

if __name__=='__main__':
 t=read()
 assert engine(t)==[1,1,2,3,3,7,2,5,4,4]
 cells,cold=boot(t)
 r,warm=simulate(t,cells)
 assert r==dict(tokens=1516,covered=1516,arithmetic=1516,longest=266,phases=2231,gates=2251,dummy=21,halt=1)
 print(dict(start=2009,cuts=[311720,430128],cold=len(cold),controller=len(warm),**r))
