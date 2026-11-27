"""Bounded closed rotations fixing the two-block EFA source boundary."""
from pathlib import Path
import sys,json,hashlib,time
from functools import lru_cache
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
s=e.s;path=H/'efa-native-pa.sites.json';raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()=='f59655cced124f4885a48239891a8cde1af780db2f4575ed6ab68f86afa4a7b7'
rows=json.loads(raw);N=[];intern={}
def node(x):
 if x not in intern:
  assert len(N)<100000,'node cap';intern[x]=len(N);N.append(x)
 return intern[x]
def conv(t):return node(t if s.leaf(t)else(conv(t[0]),conv(t[1])))
root=conv(s.tree(rows));base=root
def leaf(q):return isinstance(N[q][0],str)
@lru_cache(None)
def boundary(q):
 if leaf(q):
  o,a=N[q];return(1,0,False)if o=='CD'else(a,0,False)if o=='CB'else(0,a,False)if o=='CC'else(0,0,o=='CH')
 a,b=map(boundary,N[q]);return max(a[0]-1,b[0],0),max(a[1],b[1]-1,0),a[2]or b[2]
@lru_cache(None)
def bounds(q):
 if leaf(q):return 0,0,1,0
 a,b=map(bounds,N[q]);lead=1+a[0];return lead,max(lead,a[1],b[1]),a[2]+b[2],1+max(a[3],b[3])
def reach(q):
 seen=set();todo=[q]
 while todo:
  x=todo.pop()
  if x in seen:continue
  seen.add(x)
  if not leaf(x):todo.extend(N[x])
 return seen
@lru_cache(None)
def bad(q,run=0,flag=False):
 if leaf(q):return int(flag)
 a,b=N[q];return bad(a,run+1,flag or run+1>6)+bad(b,0,flag)
def score(q):return bounds(q)[1],bad(q),len(reach(q)),bounds(q)[3]
def rotations(q):
 if leaf(q):return
 a,b=N[q]
 if not leaf(b):
  c,d=N[b]
  if all(boundary(x)==(0,0,False)for x in(a,c,d)):yield'left',node((node((a,c)),d))
 if not leaf(a):
  c,d=N[a]
  if all(boundary(x)==(0,0,False)for x in(c,d,b)):yield'right',node((c,node((d,b))))
def replace(q,old,new):
 @lru_cache(None)
 def go(q):return new if q==old else q if leaf(q)else node(tuple(go(x)for x in N[q]))
 return go(q)
def expand(q,p=''):
 if leaf(q):return[[p,*N[q]]]
 return expand(N[q][0],p+'0')+expand(N[q][1],p+'1')
start=time.monotonic();history=[]
for step in range(6):
 if score(root)[0]<=6:break
 current=score(root);opts=[]
 for q in sorted(reach(root)):
  assert time.monotonic()-start<30,'time cap'
  for direction,n in rotations(q):
   r=replace(root,q,n);sc=score(r)
   if sc<current:opts.append((sc,q,direction,r))
 if not opts:break
 sc,q,dr,root=min(opts);history.append({'before':current,'after':sc,'direction':dr,'node':q})
new=expand(root);assert[r[1:]for r in new]==[r[1:]for r in rows];assert s.graph_intervals(new)==s.graph_intervals(rows)==s.graph_arithmetic(new)[0]
out=s.compact(new);target=H/'efa-native-pa-safe.sites.json';target.write_bytes(out)
report={'before_sha256':hashlib.sha256(raw).hexdigest(),'after_sha256':hashlib.sha256(out).hexdigest(),'before':score(base),'after':score(root),'history':history,'same_word_and_CFG':True,'metrics':s.metrics(s.tree(new)),'seconds':time.monotonic()-start}
(H/'efa-native-pa-safe.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
