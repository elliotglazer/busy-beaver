"""Finite check for the 141-state table, adapted from the earlier joint audit."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
from datetime import datetime, timezone
from arithmetic import program
assert __debug__
pin='36bbf32dcec2126cd398d9561b9457bd2b8a376573998975f1cc0f4bab58e29a'
word=Path('formula141.txt').read_text().strip()
def grammar(w):
 # I, Q, M are respectively 3K(right,left)+3, I(body,label)+1, I(column,row)+2.
 I=lambda a,b:('I',a,b)
 succ=lambda a:('s',a)
 Q=lambda a,b:succ(I(b,a))
 M=lambda a,h:succ(succ(I(a,h)))
 c,u,t='c','u','t'
 h,d=('sum','v',u),('sum','y','x')
 H,D,T='v',u,t;S=[];fields=''
 assert w.endswith('GF')
 for b in w[:-2]:
  if b in 'AHD':S.append(T);T={'A':c,'H':H,'D':D}[b]
  elif b=='R':
   assert fields=='' and D==u and H=='v'
   H,D=('sum',H,D),'0';fields+='r'
  elif b=='C':T=I(S.pop(),T)
  elif b=='i':T=succ(T)
  elif b=='X' and fields=='r':
   assert D=='0'
   D='y';fields+='y'
  else:assert b=='X';D=('sum',D,'x');fields+='x'
 assert (H,D,fields)==(h,d,'ryx')
 A7=I(I(I(c,'y'),d),I(I(d,c),I(h,c)))
 B=I(Q(d,Q(c,I(I(Q(d,c),h),h))),I(I(Q(d,Q(c,Q(d,h))),I(h,c)),c))
 x,y,r=M(h,d),M(c,d),Q(c,h)
 L=I(I(I(y,x),r),I(I(y,I(h,c)),c))
 G=I(I(I(x,Q(c,x)),Q(c,I(Q(d,L),I(I(y,r),c)))),I(d,c))
 assert S==[t,Q(u,'v'),A7,B] and T==G
def parse(raw):
 rows={}
 for line in raw.decode('ascii').splitlines():
  q,b,w,d,j=line.split();q,b,w,j=map(int,(q,b,w,j))
  assert 0<=q<141 and b in (0,1) and (q,b)not in rows
  assert w in (0,1) and d in ('L','R') and 0<=j<=141
  rows[q,b]=w,(-1 if d=='L'else 1),j
 assert len(rows)==282
 return rows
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
 for _ in range(141):R.update([r for (q,b),(w,d,r)in t.items()if q in R])
 assert R==set(range(142))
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
   assert len(Q)<4096
 assert {i for i,a in Q}=={i for i,(o,r,d) in enumerate(G)if o!='j'}
 assert ops['h']==1
 return len(Q),ops,len(cost)-len(Q),max(cost),sum(cost),early,len(cold),starts,len(hot),origin
if __name__=='__main__':
 grammar(word)
 v=0
 name='machine141.tm'
 raw=Path(name).read_bytes();assert sha256(raw).hexdigest()==pin
 t=parse(raw);G=program(word,v)
 print(name,len(raw),len(word),len(G),verify(t,G),flush=True)
 for k in [(0,0),(0,1),(1,0),(1,1),(2,0),(16,0),(25,1),(26,0),(27,0),(57,1),(69,0),(70,0),(71,0),(124,0),(124,1),(140,1)]:
  try:verify(t|{k:(k[1],1,k[0])},G)
  except (AssertionError,KeyError):continue
  raise ValueError(k)
 try:verify(t,program(word,1-v))
 except AssertionError:pass
 else:raise ValueError('wrong program')
 print('16 mutations and wrong graph rejected',datetime.now(timezone.utc).isoformat())
