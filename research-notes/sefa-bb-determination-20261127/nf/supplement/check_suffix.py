import re,zipfile,json,hashlib
from functools import lru_cache
from collections import Counter
from pathlib import Path
from typing import NamedTuple
z=zipfile.ZipFile('upstream181.zip')
keys=[]
intern={}
def node(v):
 if v not in intern:intern[v]=len(keys);keys.append(v)
 return ((intern[v],1),)
zero=()
one=node(('unit',))
def atom(x):return node(('atom',x))
def add(a,b):
 c=Counter(dict(a));c.update(dict(b));return tuple(sorted(c.items()))
def mul(a,b):
 if not a or not b:return zero
 assert len(a)==1 and a[0][0]==0
 return tuple((k,v*a[0][1]) for k,v in b)
def pair(a,b):
 if not a and not b:return zero
 return node(('pair',a,b))
def project(side,a):
 if not a:return zero
 assert len(a)==1 and a[0][1]==1 and keys[a[0][0]][0]=='pair', ('unresolved projection',a)
 return keys[a[0][0]][1+side]
token=re.compile(r'r[0-8]|[A-Za-z]+|[0-9]+|[+*()]')
def expressions(s,env):
 tok=iter(token.findall(s))
 cur=next(tok,None)
 def take():
  nonlocal cur
  x=cur;cur=next(tok,None);return x
 def unit():
  x=take()
  if x=='(':
   result=expr();assert take()==')';return result
  if x=='cantor':return pair(unit(),unit())
  if x in ('left','right'):return project(int(x=='right'),unit())
  if x.isdigit():return () if x=='0' else ((0,int(x)),)
  return env[x]
 def prod():
  v=unit()
  while cur=='*':take();v=mul(v,unit())
  return v
 def expr():
  v=prod()
  while cur=='+':take();v=add(v,prod())
  return v
 result=[]
 while cur is not None:result.append(expr())
 return result
loops='\n'.join(z.read(n).decode() for n in z.namelist() if re.search(r'Src181Loops\d+\.lean$',n))
steps={}
for line in loops.splitlines():
 match=re.match(r'theorem site(\d+) .*?Reach \(config \(\((\d+):Nat\):V\) f \(vector (.*?)\)\) \(config \(\((\d+):Nat\):V\) f \(vector (.*?)\)\) := by$',line)
 if not match:continue
 q,source,initial,dest,exprs=match.groups();q=int(q)
 if not 419<=q<2849:continue
 assert int(source)==q and initial==' '.join('r'+str(i) for i in range(9))
 steps[q]=(int(dest),exprs)
def run(tail):
 data=[atom('n'),zero,tail,atom('c'),atom('a'),atom('b'),zero,zero,atom('w')]
 q=419;count=0
 while q!=2849:
  target,body=steps[q];assert target>q
  data=expressions(body,{'r'+str(i):x for i,x in enumerate(data)})
  assert len(data)==9
  q=target;count+=1
 assert count==516
 assert [data[i] for i in (0,3,4,5,6,7,8)]==[atom('n'),atom('c'),atom('a'),atom('b'),zero,zero,atom('w')]
 rows=[data[1]];s=data[2]
 while s!=tail:rows.append(project(0,s));s=project(1,s)
 assert len(rows)==7
 return rows
r1=run(atom('W'));r2=run(atom('Z'))
assert r1==r2
print(json.dumps({'suffix_entry':419,'suffix_exit':2849,'microcontracts':516,'new_rows':len(r1),'distinct_tail_replays':2,'unresolved_projections':0}))
def imp(x,y):
 p=pair(x,y);return add(p,p)
def eq(x,y):return add(imp(x,y),one)
app=eq
def h(x,y):return add(eq(x,y),one)
def k(x):return h(x,x)
def single(x,y):return app(app(zero,k(x)),y)
def tester(x,y):return imp(imp(eq(single(x,y),x),eq(single(x,x),x)),eq(y,x))
a,b,c=map(atom,('a','b','c'))
rows=[eq(app(k(b),a),b),imp(eq(a,b),imp(eq(a,c),eq(c,b))),eq(app(app(app(one,c),a),b),app(app(c,k(b)),app(a,b))),imp(eq(c,b),eq(app(a,c),app(a,b))),imp(eq(a,c),eq(app(c,b),app(a,b))),tester(b,a),imp(eq(app(b,h(a,b)),app(a,h(a,b))),eq(a,b))]
assert r1==list(reversed(rows))
print('all seven rows match the specified Moving186 formulas and orientations')
