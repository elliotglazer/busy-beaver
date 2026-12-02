"""Alternate layouts for the same seven native replacement roots. Small seeds use the published layout."""
import random
from collections import Counter
from functools import lru_cache
from pathlib import Path
import importlib.util
donor=Path(__file__).resolve().parent.parent/"z-diagonal-chang-20261127"/"direct"/"grammar.py"
loader=importlib.util.spec_from_file_location("z352_donor_grammar",donor)
prior=importlib.util.module_from_spec(loader)
loader.loader.exec_module(prior)
shape=prior.shape

def phrase_chunks(words,prefixes,seed):
    if seed<10000:return prior.phrase_chunks(words,prefixes,seed)
    rng=random.Random(seed)
    it=iter(words)
    atoms=[(op,next(it)) if op=="push" else op for op in it]
    n=len(atoms); count=len(prefixes)
    radius=rng.choice([1,2,4,6,8,12])
    cuts=[0]+[min(n-1,max(1,j*n//count+rng.randint(-radius,radius))) for j in range(1,count)]+[n]
    if sorted(set(cuts))!=cuts: raise ValueError("duplicate boundary")
    chunks=[atoms[i:j] for i,j in zip(cuts,cuts[1:])]
    height=rng.choice((11,13,15,18,22))
    lead=rng.choice((4,5,6))
    while True:
        counts=Counter((u,v) for chunk in chunks for u,v in zip(chunk,chunk[1:]) if shape((u,v))[0]<=lead and shape((u,v))[1]<=height)
        if not counts:break
        pair=max(counts,key=lambda z:(counts[z],-shape(z)[1],rng.random()))
        if counts[pair]<2:break
        for i,c in enumerate(chunks):
            new=[];k=0
            while k<len(c):
                if k+1<len(c) and (c[k],c[k+1])==pair:
                    new.append(pair);k+=2
                else:new.append(c[k]);k+=1
            chunks[i]=new
    def finish(arr,prefix):
        while True:
            @lru_cache(None)
            def fit(i,j,z):
                if i+1==j:
                    m,h=shape(arr[i])
                    return (h,arr[i]) if z+m<=6 else (100,None)
                if z>=6:return 100,None
                best=(100,None)
                for k in sorted(range(i+1,j),key=lambda a:abs(2*a-i-j)):
                    h,l=fit(i,k,z+1)
                    if h+1>=best[0]:continue
                    d,r=fit(k,j,0)
                    if 1+max(d,h)<best[0]:best=(1+max(d,h),(l,r))
                return best
            h,node=fit(0,len(arr),len(prefix)-len(prefix.rstrip("0")))
            if node is not None and h+len(prefix)<=38:return node
            i=next((k for k,t in enumerate(arr) if isinstance(t,tuple) and not (t[0]=="push" and isinstance(t[1],str))),None)
            if i is None:raise ValueError("forbidden marker")
            arr=arr[:i]+list(arr[i])+arr[i+1:]
    return [finish(c,p) for c,p in zip(chunks,prefixes)]
