"""Q219 scope-aware freshening; bounded diagnostics, not a kernel theorem."""
from pathlib import Path
from math import isqrt
from datetime import datetime,timezone
import random,json,hashlib
H=Path(__file__).resolve().parent
F=('F',)
def pair(a,b):return (a+b)*(a+b+1)//2+b
def unpair(n):
 s=(isqrt(8*n+1)-1)//2;b=n-s*(s+1)//2;return s-b,b
def enc(f):
 k=f[0]
 if k=='F':return 1
 if k=='I':return 4*pair(enc(f[1]),enc(f[2]))
 if k=='Q':return 4*pair(enc(f[2]),f[1])+2
 return 4*pair(f[1],f[2])+{'R':1,'E':3}[k]
def replace(f,x,y):
 k=f[0]
 if k=='F':return f
 if k=='I':return (k,replace(f[1],x,y),replace(f[2],x,y))
 if k=='Q':return (k,f[1],replace(f[2],x,y))
 return (k,y if f[1]==x else f[1],y if f[2]==x else f[2])
def fresh(f,h):
 k=f[0]
 if k in ('F','R','E'):return f
 if k=='I':return (k,fresh(f[1],h),fresh(f[2],h))
 return ('Q',h,replace(fresh(f[2],h+1),f[1],h))
def lexical(f,h,stack=()):
 def label(v):
  for i in range(len(stack)-1,-1,-1):
   if stack[i]==v:return h+i
  return v
 k=f[0]
 if k=='F':return f
 if k=='I':return (k,lexical(f[1],h,stack),lexical(f[2],h,stack))
 if k=='Q':return ('Q',h+len(stack),lexical(f[2],h,stack+(f[1],)))
 return (k,label(f[1]),label(f[2]))
def binding(f,stack=()):
 def label(v):
  for i in range(len(stack)-1,-1,-1):
   if stack[i]==v:return ('bound',len(stack)-1-i)
  return ('free',v)
 k=f[0]
 if k=='F':return f
 if k=='I':return (k,binding(f[1],stack),binding(f[2],stack))
 if k=='Q':return ('Q',binding(f[2],stack+(f[1],)))
 return (k,label(f[1]),label(f[2]))
def degree(f):
 k=f[0]
 if k=='F':return 0
 if k in ('R','E'):return 2
 if k=='I':return 2*max(degree(f[1]),degree(f[2]))
 return 2*max(degree(f[2]),1)

# Frame=(original,phase,left result,left degree,fresh binder,unused0).
# Config=(stack,return value,return degree,error).
def step(cfg,h):
 frames,ret,d,error=cfg
 if not frames:return cfg
 frames=list(frames)
 n,phase,left,ldeg,new,unused=frames[-1]
 assert unused==0
 def fail():return (),0,0,1
 if n<1 or h<1:return fail()
 if phase==0:
  if n==1:frames.pop();return tuple(frames),1,0,0
  a,b=unpair(n//4);tag=n%4
  if a<1 or b<1:return fail()
  if tag==0:
   frames[-1]=(n,1,0,0,0,0);frames.append((a,0,0,0,0,0))
  elif tag==2:
   if b>=h:return fail()
   depth=sum(f[1]==3 for f in frames[:-1])
   frames[-1]=(n,3,0,0,h+depth,0);frames.append((a,0,0,0,0,0))
  else:
   if a>=h or b>=h:return fail()
   def lookup(v):
    for fr in reversed(frames[:-1]):
     if fr[1]==3 and unpair(fr[0]//4)[1]==v:return fr[4]
    return v
   ret=4*pair(lookup(a),lookup(b))+tag;d=2;frames.pop()
 elif phase==1:
  a,b=unpair(n//4);assert n%4==0
  frames[-1]=(n,2,ret,d,0,0);frames.append((b,0,0,0,0,0))
 elif phase==2:
  ret=4*pair(left,ret);d=2*max(ldeg,d);frames.pop()
 elif phase==3:
  ret=4*pair(ret,new)+2;d=2*max(d,1);frames.pop()
 else:raise AssertionError('invalid phase')
 return tuple(frames),ret,d,error

def potential(cfg):
 total=0
 for n,p,*_ in cfg[0]:
  if p==0:total+=n.bit_length()
  elif p==1:total+=unpair(n//4)[1].bit_length()
 return total

def run(c,h):
 b=max(2,c,h+c.bit_length());m=b.bit_length()
 cfg=(((c,0,0,0,0,0),),0,0,0);trace=[cfg]
 entries=0
 for _ in range(4*m):
  entries+=bool(cfg[0] and cfg[0][-1][1]==0)
  nxt=step(cfg,h)
  assert potential(nxt)<=potential(cfg)
  if cfg[0] and cfg[0][-1][1]==0:assert potential(nxt)<potential(cfg)
  assert len(nxt[0])<=m and nxt[1].bit_length()<=2*m*m and nxt[2]<=m
  trace.append(nxt);cfg=nxt
 assert not cfg[0] and entries<=m
 return b,m,trace

def pack(cfg,m):
 fields=[len(cfg[0]),cfg[1],cfg[2],cfg[3]]+[z for fr in cfg[0] for z in fr]
 fields +=[0]*(6*(m-len(cfg[0])))
 w=2*m*m
 assert all(0<=z<1<<w for z in fields)
 return sum(z<<(w*i) for i,z in enumerate(fields))

def random_formula(rng,depth):
 if not depth or rng.randrange(4)==0:
  return F if rng.randrange(5)==0 else (rng.choice(('R','E')),rng.randint(1,6),rng.randint(1,6))
 if rng.randrange(2):return ('Q',rng.randint(1,6),random_formula(rng,depth-1))
 return ('I',random_formula(rng,depth-1),random_formula(rng,depth-1))

if __name__=='__main__':
 forms=[F,('R',1,1),('Q',1,('R',1,2)),('Q',1,('Q',1,('R',1,2))),('Q',1,('I',('Q',2,('R',1,2)),('R',1,2))),('I',('Q',1,('R',1,2)),('Q',2,('R',1,2)))]
 rng=random.Random(219)
 forms +=[random_formula(rng,4) for _ in range(400)]
 cases=0;transitions=0;packed=0;maxbits=0
 for f in forms:
  c=enc(f)
  for h in (7,11):
   ff=fresh(f,h)
   assert ff==lexical(f,h)
   assert binding(ff)==binding(f)
   b,m,trace=run(c,h)
   assert trace[-1][1]==enc(ff) and trace[-1][3]==0
   assert trace[-1][2]==degree(f)<=c.bit_length()
   assert enc(ff)<=b**(m+1)
   cases+=1;transitions+=len(trace)-1
   if m<=8:
    w=32*m**3
    full=sum(pack(cfg,m)<<(w*i) for i,cfg in enumerate(trace))
    assert full.bit_length()<=256*m**4
    maxbits=max(maxbits,full.bit_length());packed+=1
 bad=0
 for f,h in [(('Q',7,('R',1,2)),7),(('R',7,1),7),(('R',1,1),1)]:
  _,_,trace=run(enc(f),h)
  assert trace[-1][3]==1;bad+=1
 # Omitting lexical shadowing or freshness changes binding structure.
 source=('Q',1,('Q',1,('R',1,2)))
 assert binding(('Q',7,('Q',8,('R',7,2))))!=binding(source);bad+=1
 assert binding(fresh(('Q',1,('R',1,7)),7))!=binding(('Q',1,('R',1,7)));bad+=1
 out={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_FRESHENING_DIAGNOSTICS_PASS','cases':cases,'transitions':transitions,'tiny_packed_traces':packed,'negative_controls':bad,'max_packed_trace_bits':maxbits,'max_input_bits':max(enc(f).bit_length() for f in forms),'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Numeric/recursive/lexical identity diagnostics. Not a T or kernel certificate.'}
 (H/'bounded-native-freshening-check.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
 print(json.dumps(out))