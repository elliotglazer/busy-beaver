"""Search segmentations of the exact KP payload. Cost charges shared states by length."""
from collections import Counter
from pathlib import Path
import json, random
D=Path(__file__).resolve().parent
base=D.parent
initial=json.loads((base/'program.json').read_bytes())['initial']
payload=''.join(str(x-2) for x in initial if x>=2)
stop=max(map(len,payload.split('1')))+1
s='0'*stop+'1'+payload+'1'+'0'*(stop+2)
s+='0'*(len(s)%2)
old=s[::-1].rjust((len(s)+7)//8*8,'0')
# The old printer terminates with one blank between its unary counter and its
# data, then enters at the second cell after that blank. Inspect its tape to
# retain the precise leading data alignment, including leading zeroes.
oldraw=json.loads((base/'fused-raw.json').read_bytes())
oldchunks=[old[i:i+8] for i in range(0,len(old),8)]
oldsize=1+9+1+9+len(oldchunks)+1+4+len({a[j:] for a in oldchunks for j in range(1,8)})
q=p=0; tape=set()
while q!=oldsize:
 v=oldraw[2*q+(p in tape)]
 if v&1:tape.add(p)
 else:tape.discard(p)
 p+=1 if v&2 else -1
 q=v>>2
low=min(tape);mid=low
while mid in tape:mid+=1
assert p==mid+2
K=mid-low
data=''.join(str(int(x in tape)) for x in range(mid+1,max(tape)+1))[::-1]
N=len(data)
def cost(words):
 counts=Counter(map(len,words))
 tails={(len(w),w[i:]) for w in set(words) for i in range(1,len(w))}
 B=max([1]+[len(w)-i for i,w in enumerate(words)])
 gap=K-len(words)-B
 # The concrete printer repairs the different unary residue after the last block.
 repair=-gap if gap<0 else 4+gap//12
 return int(len(words)+len(tails)+2*B+max(counts)+2*len(counts)+repair)
def align(k):
 a=N%k or k
 return [data[:a]]+[data[i:i+k] for i in range(a,N,k)]
best=10**9
def record(words):
 global best
 val=cost(words)
 if val<best:
  best=val; print(val,len(words),flush=True)
  (D/'segments.json').write_text(json.dumps(dict(oldPrinter=oldsize,oldUnary=K,score=val,words=words),separators=(',',':')))
L=44
freq={l:Counter(data[i+1:i+l] for i in range(N-l+1)) for l in range(2,L+1)}
for k in range(5,12):record(align(k))
def optimize(k,exponent,price,keep=4):
 # For each suffix model the cost of its emitter nodes amortized across
 # potential occurrences. Refit on the boundaries actually used by the parse.
 counts=freq
 penalty=1
 initial=[(0,0)]
 for step in range(5):
  costs={1:{'':1.}, k:{v:1. for v in freq[k]}}
  for l in range(3,L+1):
   if l==k:continue
   pool={}
   for x,ct in counts.get(l,{}).items():
    if ct<2:continue
    pl=0
    for j in range(len(x)):
     pl+=(counts.get(len(x)-j+1,{}).get(x[j:],1))**(-exponent)
    pool[x]=1+price*pl
   if pool:costs[l]=pool
  dp=[1e8]*(N+1); widths=[1]*(N+1);dp[N]=0.
  for i in range(N-1,-1,-1):
   for l,rr in costs.items():
    if i+l>N:continue
    c=rr.get(data[i+1:i+l],1e6)+dp[i+l]
    if c<dp[i]:dp[i]=c;widths[i]=l
  pos=0;words=[]
  while pos<N:
   l=widths[pos];words.append(data[pos:pos+l]);pos+=l
  record(words)
  cs={l:Counter() for l in range(1,L+1)}
  for w in words:
   for j in range(1,len(w)):cs[len(w)-j+1][w[j:]]+=1
  counts=cs
if __name__=='__main__':
 for k in [7,8,6,9,5]:
  for e in [0.65,0.85,0.48]:
   for price in [0.7,1.3,0.35,2.0]:
    optimize(k,e,price)
