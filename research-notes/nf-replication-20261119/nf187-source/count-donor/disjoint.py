"""Check disjunctive zero/small/large values on all non-counter registers."""
import abstract_regs as ar
from collections import deque,Counter
import sys,json,time
g=ar.g
caps=list(map(int,sys.argv[1])) if len(sys.argv)>1 else [2,1,1,1,1,2,2,1]
steps=[1]
for k in caps:steps.append(steps[-1]*(k+1))
S=steps[-1];N=len(g)
assert S*N<=40000000
seen=bytearray(S*N)
def add(i,v):
    code=S*i+v
    if not seen[code]:seen[code]=1;queue.append(code)
queue=deque()
add(40,min(2,caps[2])*steps[2])
beg=time.perf_counter()
while queue:
    code=queue.popleft();pc,v=divmod(code,S);c=g[pc]
    if c[0]=="J":add(c[-1],v);continue
    r=c[1]
    if r==0:
        add(c[-1] if c[0]=="CI" else c[3],v)
        if c[0]=="CD" and not c[4]:add(c[2],v)
        continue
    slot=steps[r-1];k=caps[r-1];n=(v//slot)%(k+1)
    if c[0]=="CI":add(c[2],v+slot if n<k else v)
    elif n==0:
        if not c[4]:add(c[2],v)
    else:
        add(c[3],v-slot)
        if n==k:add(c[3],v)
dead=[i for i in range(N) if not any(seen[i*S:(i+1)*S])]
print("states",sum(seen),"time",time.perf_counter()-beg,"dead",len(dead),dead,flush=True)
receipt={"caps":caps,"states":sum(seen),"dead":dead}
(ar.out/("disjoint-"+"".join(map(str,caps))+".json")).write_text(json.dumps(receipt)+"\n")
