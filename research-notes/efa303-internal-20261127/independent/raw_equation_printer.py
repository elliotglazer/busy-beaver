"""Exact flat raw C proofs to the nineteen-rule Equation DAG.
Production target is raw1 / Equation(0,4). Prefix mode is explicit test support.
No ordinary-EFA proof printer or semantic evaluation is claimed.
"""
from pathlib import Path
import json,hashlib

def pair(a,b):return (a+b)*(a+b+1)//2+b
def C(a,b):return 4*pair(a,b)
def P(a,b):return C(a,b)+3
def U(a,b):return C(a,b)+2
E=P
def rule(i,a,b,c):
 # Ordered exactly as Meaning.lean Calculus.axioms, not historical row labels.
 if i==0:return (), (C(17,P(25,0)),25)
 if i==1:return (), (C(C(a,b),c),C(a,C(b,c)))
 if i==2:return (), (C(a,25),a)
 if i==3:return (), (C(0,a),0)
 if i==4:return (), (C(5,P(a,b)),a)
 if i==5:return (), (C(9,P(a,b)),b)
 if i==6:return (), (C(U(a,b),P(0,25)),a)
 if i==7:return (), (C(U(a,b),P(C(1,5),9)),C(13,P(U(a,b),b)))
 if i==8:return (), (C(13,P(25,0)),25)
 if i==9:return (), (C(13,P(5,C(1,9))),C(1,13))
 if i==10:return (), (C(17,P(0,25)),0)
 if i==11:return (), (C(17,P(C(1,5),C(1,9))),17)
 if i==12:return (), (C(21,0),C(1,0))
 if i==13:return (), (C(21,1),C(13,P(21,21)))
 if i==14:return ((c,a),(c,b)), (a,b)
 if i==15:return ((a,b),), (C(a,c),C(b,c))
 if i==16:return ((a,b),), (C(c,a),C(c,b))
 if i==17:return ((C(5,a),C(5,b)),(C(9,a),C(9,b))), (a,b)
 if i==18:return ((C(a,P(0,25)),C(b,P(0,25))),
  (C(a,P(C(1,5),9)),C(c,P(5,P(a,9)))),
  (C(c,P(5,P(b,9))),C(b,P(C(1,5),9)))), (a,b)
 raise ValueError('axiom index')
def head(i,a,b,c,consumed=0):
 pre,out=rule(i,a,b,c);f=E(*out)
 for x in reversed(pre[consumed:]):f=C(E(*x),f)
 return f

def gamma(n):
 b=bin(n+1)[2:];return '1'*len(b)+'0'+b
def encode(rows):
 word=gamma(len(rows))
 for tag,conclusion,args in rows:
  word+=gamma(tag)+gamma(conclusion)+''.join(gamma(x) for x in args)
 return int('1'+word,2)
def decode(code):
 if not isinstance(code,int) or code<=0:raise ValueError('positive word code')
 bits=bin(code)[3:];pos=0
 def get():
  nonlocal pos
  start=pos
  while pos<len(bits) and bits[pos]=='1':pos+=1
  size=pos-start
  if not size or pos>=len(bits):raise ValueError('gamma header')
  pos+=1
  if pos+size>len(bits) or bits[pos]!='1':raise ValueError('gamma payload')
  n=int(bits[pos:pos+size],2)-1;pos+=size;return n
 count=get()
 if count<1 or count>len(bits)-pos:raise ValueError('line count')
 rows=[]
 for _ in range(count):
  tag,out=get(),get()
  if tag not in range(5):raise ValueError('tag')
  args=tuple(get() for _ in range({0:0,1:0,2:4,3:0,4:2}[tag]))
  rows.append((tag,out,args))
 if pos!=len(bits):raise ValueError('trailing bits')
 return rows

def extract_rows(rows,require_target=True):
 if not rows:raise ValueError('empty proof')
 annotations=[];nodes=[]
 def emit(i,a,b,c,refs):
  pre,out=rule(i,a,b,c)
  if len(refs)!=len(pre):raise ValueError('premise count')
  for ref,eq in zip(refs,pre):
   if not 0<=ref<len(nodes) or tuple(nodes[ref][-2:])!=eq:raise ValueError('equation premise')
  nodes.append((i,a,b,c,tuple(refs),*out))
  return ('eq',len(nodes)-1)
 for line,(tag,out,args) in enumerate(rows):
  if not all(isinstance(x,int) and x>=0 for x in (tag,out,*args)):raise ValueError('natural fields')
  if tag in(0,1,3):
   expected={0:0,1:2,3:7324}[tag]
   if args or out!=expected:raise ValueError('constant row')
   ann=({0:('zero',),1:('dummy',),3:('bridge',)})[tag]
  elif tag==2:
   if len(args)!=4:raise ValueError('axiom fields')
   i,a,b,c=args
   if not 0<=i<19 or out!=head(i,a,b,c):raise ValueError('axiom conclusion')
   pre,_=rule(i,a,b,c)
   ann=('horn',i,a,b,c,()) if pre else emit(i,a,b,c,())
  elif tag==4:
   if len(args)!=2 or any(j>=line for j in args):raise ValueError('earlier references')
   minor,major=args
   if rows[major][1]!=C(rows[minor][1],out):raise ValueError('MP literal equation')
   old=annotations[major]
   if old[0]=='zero':
    if rows[minor][1]!=0 or out!=0:raise ValueError('zero alias')
    ann=('zero',)
   elif old[0]=='bridge':
    if rows[minor][1]!=59 or out!=1 or annotations[minor][0]!='eq':raise ValueError('bridge')
    ref=annotations[minor][1]
    if tuple(nodes[ref][-2:])!=(0,4):raise ValueError('bridge goal')
    ann=('false',ref)
   elif old[0]=='horn':
    _,i,a,b,c,refs=old
    pre,_=rule(i,a,b,c)
    if annotations[minor][0]!='eq':raise ValueError('Horn equality minor')
    ref=annotations[minor][1]
    if tuple(nodes[ref][-2:])!=pre[len(refs)]:raise ValueError('Horn premise')
    refs=refs+(ref,)
    if out!=head(i,a,b,c,len(refs)):raise ValueError('residual endpoint')
    ann=emit(i,a,b,c,refs) if len(refs)==len(pre) else ('horn',i,a,b,c,refs)
   else:raise ValueError('nonimplication major')
  else:raise ValueError('unknown row')
  annotations.append(ann)
 last=annotations[-1]
 if require_target and (rows[-1][1]!=1 or last[0]!='false'):raise ValueError('target1 required')
 return {'nodes':nodes,'annotations':annotations,'root':last[1] if last[0] in('eq','false') else None,'final_class':last[0]}
def extract(code,require_target=True):return extract_rows(decode(code),require_target)

# Independent rule checker uses the frozen symbolic AST, not rule()/head().
def _asts():
 p=Path(__file__).resolve().parent/'source-copy/inputs/ax-current-source-check.json'
 data=p.read_bytes()
 if hashlib.sha256(data).hexdigest()!='379fe9cccd2cfc1211e91fae29ec1d6a53180838651b3cddbd2fabbc332052c3':raise ValueError('axiom AST pin')
 return json.loads(data)['frozen_axiom_ASTs']
def ast_rule(i,a,b,c):
 env={'a':a,'b':b,'c':c}
 def val(t):
  if isinstance(t,int):return t
  if isinstance(t,str):return env[t]
  op,x,y=t;u,v=val(x),val(y)
  z=4*((u+v)*(u+v+1)//2+v)
  return z+{'comp':0,'imp':0,'eqCode':3,'pairCode':3,'sumCode':2}[op]
 node=_asts()[i];pre=[]
 while node[0]=='imp':
  eq,node=node[1],node[2]
  if eq[0]!='eqCode':raise ValueError('non-equality antecedent')
  pre.append((val(eq[1]),val(eq[2])))
 if node[0]!='eqCode':raise ValueError('non-equality head')
 return tuple(pre),(val(node[1]),val(node[2]))
def verify_equations(nodes,root=None,require_target=True):
 if not nodes:raise ValueError('empty equation proof')
 for k,(i,a,b,c,refs,l,r) in enumerate(nodes):
  if not all(isinstance(x,int) and x>=0 for x in (i,a,b,c,*refs,l,r)) or i>=19:raise ValueError('equation fields')
  pre,out=ast_rule(i,a,b,c)
  if out!=(l,r) or len(pre)!=len(refs):raise ValueError('equation rule shape')
  for ref,eq in zip(refs,pre):
   if ref>=k or tuple(nodes[ref][-2:])!=eq:raise ValueError('equation earlier premise')
 if root is None:root=len(nodes)-1
 if not 0<=root<len(nodes):raise ValueError('equation root')
 if require_target and tuple(nodes[root][-2:])!=(0,4):raise ValueError('equation target0=4')
 return True
def reinsert(nodes,root=None,require_target=True):
 verify_equations(nodes,root,require_target)
 if root is None:root=len(nodes)-1
 raw=[];ends=[]
 for i,a,b,c,refs,l,r in nodes[:root+1]:
  raw.append((2,head(i,a,b,c),(i,a,b,c)));at=len(raw)-1
  for count,ref in enumerate(refs,1):
   raw.append((4,head(i,a,b,c,count),(ends[ref],at)));at=len(raw)-1
  ends.append(at)
 if require_target:
  raw.append((3,7324,()));raw.append((4,1,(ends[root],len(raw)-1)))
 return raw

def encode_equations(nodes,root=None,require_target=True):
 verify_equations(nodes,root,require_target)
 if root is None:root=len(nodes)-1
 fields=[len(nodes),root]
 for i,a,b,c,refs,l,r in nodes:fields.extend((i,a,b,c,len(refs),*refs,l,r))
 return int('1'+''.join(gamma(x) for x in fields),2)
def decode_equations(code,require_target=True):
 if not isinstance(code,int) or code<=0:raise ValueError('positive equation word')
 bits=bin(code)[3:];pos=0
 def get():
  nonlocal pos
  start=pos
  while pos<len(bits) and bits[pos]=='1':pos+=1
  size=pos-start
  if not size or pos>=len(bits):raise ValueError('equation gamma')
  pos+=1
  if pos+size>len(bits) or bits[pos]!='1':raise ValueError('equation gamma payload')
  x=int(bits[pos:pos+size],2)-1;pos+=size;return x
 n,root=get(),get()
 if n<1 or n>len(bits)-pos or root>=n:raise ValueError('equation count/root')
 nodes=[]
 for _ in range(n):
  i,a,b,c,k=get(),get(),get(),get(),get()
  if k>3:raise ValueError('equation premise count')
  refs=tuple(get() for _ in range(k));l,r=get(),get()
  nodes.append((i,a,b,c,refs,l,r))
 if pos!=len(bits):raise ValueError('equation trailing bits')
 verify_equations(nodes,root,require_target)
 return nodes,root
