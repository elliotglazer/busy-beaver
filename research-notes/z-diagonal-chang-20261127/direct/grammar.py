"""Share repeated instruction phrases while keeping the ZF192 address marker unambiguous."""
from collections import Counter
from functools import cache
import random

@cache
def shape(node):
    if isinstance(node,str):
        return {'push':(2,8),'copyH':(2,4),'copyD':(2,4),'copyA':(2,4),'cons':(3,7),'incT':(0,0)}[node]
    a,h=shape(node[0]);b,k=shape(node[1])
    return 1+a,1+max(h,k)

def phrase_chunks(words,prefixes,seed=0):
    rng=random.Random(seed)
    src=[];it=iter(words)
    for op in it:
        src.append((op,next(it)) if op=='push' else op)
    chunks=[src[i*len(src)//len(prefixes):(i+1)*len(src)//len(prefixes)] for i in range(len(prefixes))]
    maxheight=rng.choice([7,8,9,10,12,14]);maxzero=rng.choice([4,5]);limit=rng.choice([2,3])
    def compatible(pair):
        zero,h=shape(pair)
        return zero<=maxzero and h<=maxheight
    saved=set()
    while True:
        scores=Counter(pair for chunk in chunks for pair in zip(chunk,chunk[1:]) if compatible(pair))
        if not scores:break
        pair,n=max(scores.items(),key=lambda a:(a[1]+(a[0] in saved)*1.5, -shape(a[0])[rng.randrange(2)],rng.random()))
        if n<limit:break
        saved.add(pair)
        for j,chunk in enumerate(chunks):
            v=[];i=0
            while i<len(chunk):
                if i+1<len(chunk) and (chunk[i],chunk[i+1])==pair:v.append(pair);i+=2
                else:v.append(chunk[i]);i+=1
            chunks[j]=v
    def finish(chunk,prefix):
        # An interval tree with minimum height for each incoming left suffix.
        from functools import lru_cache
        arr=chunk;maxrun=6
        @lru_cache(None)
        def rec(i,j,z):
            if i+1==j:
                a,h=shape(arr[i]);return (h,arr[i]) if z+a<=maxrun else (100,None)
            if z>=maxrun:return 100,None
            mid=(i+j)//2;candidates=range(i+1,j)
            best=(100,None)
            for k in sorted(candidates,key=lambda k:abs(k-mid)):
                h,l=rec(i,k,z+1)
                if h+1>best[0]:continue
                g,r=rec(k,j,0)
                cost=1+max(h,g)
                if cost<best[0]:best=(cost,(l,r))
            return best
        z=len(prefix)-len(prefix.rstrip('0'))
        h,node=rec(0,len(arr),z)
        if node is None or h+len(prefix)>38:
            # A previously shared phrase at the cut may be too deep to reuse here.
            idx=next((i for i,p in enumerate(arr) if isinstance(p,tuple) and isinstance(p[0],tuple)),None)
            if idx is None:raise ValueError("layout")
            return finish(arr[:idx]+list(arr[idx])+arr[idx+1:],prefix)
        return node
    return [finish(chunk,p) for chunk,p in zip(chunks,prefixes)]
