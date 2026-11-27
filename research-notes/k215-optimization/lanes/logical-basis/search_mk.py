"""Bounded condensed-detachment search for K plus shortened Lukasiewicz row M."""
import time,heapq,json
from pathlib import Path
I=lambda a,b:(a,b)
K=I(0,I(1,0))
M=I(I(I(0,1),2),I(I(2,0),0))
S=I(I(0,I(1,2)),I(I(0,1),I(0,2)))
L=I(I(I(0,1),2),I(I(2,0),I(3,0)))
B=I(I(0,1),I(I(2,0),I(2,1)))
goals={'I':I(0,0),'S':S,'L':L,'B':B}
def size(t):return 1 if isinstance(t,int) else 1+size(t[0])+size(t[1])
def canon(t):
 d={}
 def f(t):
  if isinstance(t,int):
   if t not in d:d[t]=len(d)
   return d[t]
  return f(t[0]),f(t[1])
 return f(t)
def shift(t):return t+100 if isinstance(t,int) else (shift(t[0]),shift(t[1]))
def det(major,minor):
 if isinstance(major,int):return 0
 sub={}
 def walk(t):
  while isinstance(t,int) and t in sub:t=sub[t]
  return t
 def occurs(v,t):
  t=walk(t)
  return t==v if isinstance(t,int) else occurs(v,t[0]) or occurs(v,t[1])
 def un(a,b):
  a=walk(a);b=walk(b)
  if a==b:return True
  if isinstance(a,int):
   if occurs(a,b):return False
   sub[a]=b;return True
  if isinstance(b,int):return un(b,a)
  return un(a[0],b[0]) and un(a[1],b[1])
 if not un(major[0],shift(minor)):return None
 def app(t):
  t=walk(t)
  return t if isinstance(t,int) else (app(t[0]),app(t[1]))
 return canon(app(major[1]))
def matches(p,t):
 s={}
 def go(p,t):
  if isinstance(p,int):
   if p in s:return s[p]==t
   s[p]=t;return True
  return not isinstance(t,int) and go(p[0],t[0]) and go(p[1],t[1])
 return go(p,t)
fs=[];records=[];seen=set();heap=[];queued=set();serial=0;start=time.monotonic();found={}
def queue(f,parents):
 global serial
 if f is None or f in seen or f in queued or size(f)>25:return
 if len(heap)>15000:return
 serial+=1;heapq.heappush(heap,(size(f),serial,f,parents));queued.add(f)
queue(K,('K',));queue(M,('M',))
while heap and len(fs)<1600 and time.monotonic()-start<40:
 _,_,f,parents=heapq.heappop(heap);queued.remove(f)
 if f in seen:continue
 seen.add(f);k=len(fs);fs.append(f);records.append({'formula':f,'parents':parents})
 for name,g in goals.items():
  if name not in found and matches(f,g):found[name]=k;print('FOUND',name,k,f,flush=True)
 if 'L' in found:break
 for j,g in enumerate(fs):
  queue(det(f,g),(k,j));queue(det(g,f),(j,k))
rec={'status':'BOUNDED_SEARCH','theorems':len(fs),'queued':len(heap),'elapsed':time.monotonic()-start,'goals_found':found,'basis':{'K':K,'M':M},'records':records}
Path(__file__).with_name('mk-search-result.json').write_text(json.dumps(rec,separators=(',',':'))+'\n')
print(json.dumps({k:v for k,v in rec.items() if k!='records'}))
