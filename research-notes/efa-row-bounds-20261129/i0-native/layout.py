"""Deterministic perturbations of the native block layout, independent of the source."""
import math, random
from collections import Counter
def layout(seed,base,native,seq,edges,nop):
    rng=random.Random(seed);word=base[:]
    penalty=rng.choice([0,0.1,0.4,1,2]);bonus=rng.choice([0,0.1,0.5,1,2])
    def lead(t):
        n=0
        while t<0:n+=1;t=edges[t][0]
        return n
    while len(word)>1:
        pairs=Counter(zip(word,word[1:]));opts=[]
        for pair,k in pairs.items():
            t=seq(*pair)
            if k<2 and t not in native:continue
            score=k+bonus*(t in native)-penalty*max(0,lead(t)-4)+rng.random()*rng.choice([0.5,1,1.5])
            opts.append((score,pair,t))
        if not opts:break
        _,pair,t=max(opts)
        if lead(t)>6:t=seq(seq(nop,pair[0]),pair[1])
        new=[];i=0
        while i<len(word):
            if i+1<len(word) and (word[i],word[i+1])==pair:new.append(t);i+=2
            else:new.append(word[i]);i+=1
        word=new
    # Perturb the balance of concatenations. Each merge is between two
    # complete producers with zero scratch at the join.
    offset=rng.randint(0,5)
    while len(word)>9:
        new=[];i=0
        while i<len(word):
            if i+1<len(word) and (i+offset)%5:
                p=word[i:i+2];t=seq(*p)
                if lead(t)>6:t=seq(seq(nop,p[0]),p[1])
                new.append(t);i+=2
            else:new.append(word[i]);i+=1
        offset=rng.randint(0,5);word=new
    return word

