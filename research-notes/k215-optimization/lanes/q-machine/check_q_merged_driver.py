"""Bounded primitive tests and symbolic composition check for Q's full AX body."""
from pathlib import Path
import json,time
import q_merged_predecessor as m
q=m.q;s=m.s;d=m.d

def pair(x,y):return (x+y)*(x+y+1)//2+y

def run_macro(tokens,params):
 root=(q.balance([m.mac[k] for k in tokens]),('CH',None))
 rows=s.sites(root);cfg,_=s.graph_arithmetic(rows);assert cfg==s.graph_intervals(rows)
 rs=[0]*9
 for k,v in params.items():rs[{'a':4,'b':5,'c':3}[k]]=v
 original=rs.copy();at=0
 for steps in range(100000):
  (op,*args),nexts=cfg[at]
  if op=='halt':
   assert all(rs[k]==original[k] for k in (0,3,4,5,8))
   assert rs[2]==rs[6]==rs[7]==0
   return rs[1],steps
  if op=='increment':rs[args[0]]+=1;at=nexts[0]
  elif op=='decrement':
   r=args[0]
   if rs[r]:rs[r]-=1;at=nexts[1]
   else:at=nexts[0]
  else:at=nexts[0]
 raise AssertionError('Macro step bound')

start=time.monotonic();cases=0;maxsteps=0
for a in range(8):
 for b in range(8):
  for tag in ('A','I','E'):
   got,n=run_macro(['a','b',tag],{'a':a,'b':b,'c':3})
   assert got==2*pair(a,b)+(tag=='E');cases+=1;maxsteps=max(maxsteps,n)
for constant in ('0','1','3','5','7'):
 got,n=run_macro([constant],{});assert got==int(constant);cases+=1
# Exact prefix decomposition, including the timing of both input reads.
prefix=['readB','c','a','readA','I','a','I','a','c','I','b','c','I','I','I']
assert sum((d.flat(d.mac[k]) for k in prefix),())==d.flat(d.base)[41:401]
# Symbolic execution has no bounds on values. Only previously identified total
# arithmetic helper contracts are used here, so this is a composition check.
u=('var','u');oldh=('var','oldh');y=('var','y');delta=('var','delta');c=('var','c')
regs={'a':u,'b':oldh,'c':c};stack=[('tail',)];top=('oldT',)
def plus(a,b):return ('sum',a,b)
def push(a):
 global top
 stack.append(top);top=a
def execute(k):
 global top
 if k=='readB':regs['b']=plus(oldh,y)
 elif k=='readA':regs['a']=plus(u,delta)
 elif k in regs:push(regs[k])
 elif k.isdigit():push(int(k))
 elif k in ('I','A','E'):
  left=stack.pop();top=('C',1 if k=='E' else 0,left,top)
 else:raise AssertionError(k)
for k in prefix:execute(k)
rho=top
for k in m.tokens:execute(k)
def encode(f):
 if isinstance(f,str):return int(f) if f.isdigit() else (u if f=='u' else regs[f])
 tag,a,b=f;return ('C',int(tag=='E'),encode(a),encode(b))
expected=[encode(q.axioms[-1][1])]+[encode(f) for _,f in m.axioms]
assert rho==expected[0]
assert stack==[('tail',),('oldT',)]+expected[:-1] and top==expected[-1]
# Last AX row is a positive implication at the Discard reset tuple.
def numeric(f,env):
 if isinstance(f,str):return int(f) if f.isdigit() else env[f]
 tag,a,b=f;return 2*pair(numeric(a,env),numeric(b,env))+int(tag=='E')
last=numeric(m.axioms[-1][1],dict(a=0,b=0,c=1))
assert last>0 and last%2==0
# The goal tester's literal five increments were changed to exactly seven;
# its comparison and fallback branch remain byte-for-byte unchanged.
oldrows=s.sites(d.base);newrows=s.sites(m.source)
oldcfg=s.graph_intervals(oldrows);newcfg=s.graph_intervals(newrows)
shift=len(d.flat(m.emitter))-(3037-401)
goal_at=3044+shift
assert [x[1:] for x in newrows[goal_at:goal_at+7]]==[['CI',6]]*7
# Run the unchanged NIP branch, stopping at its old outer CB leaf.
goal_cases=0
for h in range(14):
 rs=[0]*9;rs[1]=2;rs[2]=pair(3,4);rs[5]=h
 at=goal_at;halted=False
 stop=3075+shift+2
 for steps in range(10000):
  if at==stop:break
  (op,*args),nexts=newcfg[at]
  if op=='halt':halted=True;break
  if op=='increment':rs[args[0]]+=1;at=nexts[0]
  elif op=='decrement':
   r=args[0]
   if rs[r]:rs[r]-=1;at=nexts[1]
   else:at=nexts[0]
  else:at=nexts[0]
 else:raise AssertionError('Goal-test bound')
 assert halted==(h==7),(h,at,rs)
 if not halted:assert rs[1]==2 and rs[5]==3 and rs[2]==4 and rs[6]==rs[7]==0,(h,rs)
 goal_cases+=1
out={'status':'PASS', 'primitive_macro_cases':cases,'maximum_macro_steps':maxsteps,
 'symbolic_AX_families':len(expected),'goal_test_cases':goal_cases,
 'last_discard_axiom_positive':True,'seconds':time.monotonic()-start,
 'scope':'Exact macro/AX composition and bounded goal tester checks. Uses published universal helper proofs; not a binary TM verification.'}
Path(__file__).with_name('q-merged-driver-check.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))

