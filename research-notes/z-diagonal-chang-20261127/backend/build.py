from ports import S,ports,tab,window,mapped,bind,HERE,D,removed
from formula import formula,compile_ops,check_ops
from collections import deque
from functools import cache
from pathlib import Path
import sys,json,hashlib
H=-1; SBASE=124
frozen='e' # the full donor is independently reconstructed and hashed below.
def digest(b):return hashlib.sha256(b).hexdigest()
def rawbytes(t,n):
 return ''.join(f'{q} {b} {w} {"R" if d==1 else "L"} {v}\n' for q in range(n) for b in (0,1) for w,d,v in [t[q,b]]).encode()
def build(mode,memonly):
 ast=formula(mode,memonly)
 ops=compile_ops(ast);check_ops(ops,ast)
 stem=mode+('-membership' if memonly else '-raw')
 (HERE/(stem+'-formula.json')).write_text(json.dumps(ast,separators=(',',':'))+'\n')
 phase=['main',*ports];N=len(phase)
 T={};fresh=192*N
 def alloc():
  nonlocal fresh
  v=fresh;fresh+=1;return v
 cache2={}
 def node(r0,r1):
  k=r0,r1
  if k in cache2:return cache2[k]
  n=alloc();T[n,0]=r0;T[n,1]=r1;cache2[k]=n;return n
 def direct(d,q):return node((0,d,q),(1,d,q))
 def walk(n,d,k):
  for _ in range(n):k=direct(d,k)
  return k
 def root(p):return 192*phase.index(p)+157
 def path(i):return S['sites'][i][0]
 trigger=mapped(bind[164][1]);finish=mapped(bind[304][2])
 # Every donor contextual address fits within the finite checked window.
 width=max(len(path(i)) for i in range(len(S['sites'])) if i not in removed)
 assert width<=38
 def install(i,p):
  addr=path(i);k=walk(width,1,root(p))
  for j in reversed(range(width)):
   w=int(j>=len(addr) or addr[j]=='0');k=node((w,-1,k),(w,-1,k))
  return k
 def gotoken(p):
  i,stop=ports[p]
  k=walk(SBASE-2,-1,install(i,p));loop=alloc()
  T[loop,1]=(1,-1,loop);T[loop,0]=(0,-1,k)
  return loop
 token={p:gotoken(p) for p in ports}
 clean=alloc();back=walk(SBASE-2,-1,install(finish,'main'))
 T[clean,1]=(0,-1,clean);T[clean,0]=(0,-1,back)
 read=alloc();T[read,0]=(0,-1,clean);T[read,1]=(1,-1,clean)
 for p in reversed(ops):read=node((1,-1,token[p]),(1,1,read))
 advance=walk(SBASE,1,read)
 def intercept(i,p):
  # Preserve every inspected bit, including all bits on the failed-prefix branch.
  sig=path(i);k=walk(len(sig),1,advance)
  for j in reversed(range(len(sig))):
   b=int(sig[j]=='0');no=walk(j+1,1,root(p))
   targets=[no,no];targets[b]=k;k=node((0,-1,targets[0]),(1,-1,targets[1]))
  return k
 hooks={p:intercept(trigger if p=='main' else ports[p][1],p) for p in phase}
 for idx,p in enumerate(phase):
  for (q,b),(w,d,j) in tab.items():
   dest=H if j==192 else hooks[p] if j==157 else 192*idx+j
   T[192*idx+q,b]=w,d,dest
 def simulate(q,h,t,stop,limit):
  for step in range(limit+1):
   if stop(q,h,step):return q,h,step
   assert q!=H
   w,d,q=T[q,int(h in t)]
   if w:t.add(h)
   else:t.discard(h)
   h+=d
  raise AssertionError(('fuel',q,h))
 # The original blank setup visits root at earlier offsets. Require exact terminal tape.
 t0=set();q=h=0
 for n in range(44181):
  w,d,q=tab[q,int(h in t0)]
  if w:t0.add(h)
  else:t0.discard(h)
  h+=d
 assert q==157
 t=set();_,hh,start_steps=simulate(0,0,t,lambda z,pos,_: z==hooks['main'] and pos==h and t==t0,300000)
 assert hh==h and t==t0 and max(t)-h<SBASE-1
 # An absolute scratch origin is fixed relative to the address root across all arithmetic.
 # Replay the full command selector from every matching exit, retaining hostile exterior cells.
 def win(i):return {j-38 for j in window(i)}
 scratch=set()
 clock=0
 for n in range(len(ops)+1):
  p='main' if n==0 else ops[n-1]
  i=trigger if n==0 else ports[p][1]
  newp=ops[n] if n<len(ops) else 'main'
  newi=ports[newp][0] if n<len(ops) else finish
  t=win(i)|scratch|{-80,-79,SBASE+len(ops)+2}
  _,_,steps=simulate(hooks[p],0,t,lambda q,h,k:k>0 and h==0 and q==root(newp),6*(SBASE+len(ops)+width)+30)
  if n<len(ops):scratch.add(SBASE+n)
  else:scratch=set()
  assert t==win(newi)|scratch|{-80,-79,SBASE+len(ops)+2},(n,p,newp)
  clock+=steps
 # All alternate matched-program roots preserve their input until entering the original decoder.
 failed=0
 for p in phase:
  match=trigger if p=='main' else ports[p][1]
  for i in range(len(S['sites'])):
   if i in removed or i==match:continue
   t=win(i)|{-80,144};old=t.copy()
   simulate(hooks[p],0,t,lambda q,h,k:k>0 and h==0 and q==root(p),2*width+1)
   assert t==old;failed+=1
 order=[];seen={0};todo=deque([0])
 while todo:
  q=todo.popleft();order.append(q)
  for b in (0,1):
   v=T[q,b][2]
   if v!=H and v not in seen:seen.add(v);todo.append(v)
 # Minimize the concrete deterministic binary rows. Terminal has its own class.
 blocks={q:0 for q in order};blocks[H]=-1
 while True:
  signatures={};nxt={H:-1}
  for q in order:
   sig=tuple((w,d,blocks[v]) for w,d,v in (T[q,0],T[q,1]))
   nxt[q]=signatures.setdefault(sig,len(signatures))
  if all(blocks[q]==nxt[q] for q in order):break
  blocks=nxt
 size=len(signatures);blocks[H]=size;result={}
 for q in order:
  for b in (0,1):
   w,d,v=T[q,b];val=w,d,blocks[v];idx=blocks[q],b
   assert result.setdefault(idx,val)==val
 data=rawbytes(result,size);(HERE/(stem+'.tm')).write_bytes(data)
 meta={'basis':mode,'membershipOnly':memonly,'literalStates':size,'sha256':digest(data),'beforeQuotient':len(order),'macroCount':len(ops),'macroPorts':ports,'trigger':trigger,'exit':finish,'startupSteps':start_steps,'selectorSteps':clock,'matchedSelectors':len(ops)+1,'failedPrefixChecks':failed,'donorSha256':digest(rawbytes(tab,192)),'frameWidth':width,'program':ops}
 (HERE/(stem+'-receipt.json')).write_text(json.dumps(meta,separators=(',',':'))+'\n')
 print(stem,size,digest(data),len(ops),start_steps,flush=True)
if __name__=='__main__':
 donor=(D/'zf192.tm').read_bytes()
 assert rawbytes(tab,192)==donor
 print('donor',len(tab)//2,digest(donor),flush=True)
 for mode in (sys.argv[1:] or ['diagonal-fallback','diagonal-seed','diagonal-only','power']):
  for m in [False,True]:build(mode,m)
