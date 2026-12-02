"""Choose reusable read-tree phrases before splitting either unchanged macro word."""
from collections import Counter
from functools import lru_cache
import random

def configure(native,seed):
    import grammar
    shape=grammar.shape
    rng=random.Random(seed)
    heads=[op for t in native.heads(native.eq) for op in native.assemble(t)]
    words=[heads,native.gateword]
    def tokenize(word):
        it=iter(word);return tuple((x,next(it)) if x=='push' else x for x in it)
    trees=[list(tokenize(word)) for word in words]
    bound=rng.choice([5,6,6]);height=rng.choice([13,16,19,22,25,28]);salt=rng.choice([.12,.28,.45,.8]);atleast=2
    while True:
        freq=Counter(p for row in trees for p in zip(row,row[1:]) if shape(p)[0]<=bound and shape(p)[1]<=height)
        offers=[p for p in freq if freq[p]>=atleast]
        if not offers:break
        p=max(offers,key=lambda p:freq[p]+rng.random()*salt-.01*shape(p)[1]-.025*shape(p)[0])
        for j,row in enumerate(trees):
            result=[];i=0
            while i<len(row):
                if i+1<len(row) and (row[i],row[i+1])==p:result.append(p);i+=2
                else:result.append(row[i]);i+=1
            trees[j]=result
    @lru_cache(None)
    def weight(p):return 1 if isinstance(p,str) else weight(p[0])+weight(p[1])
    mix=rng.choice([0,.25,.5,.7,1])
    def split(word,prefixes,method):
        row=list(trees[words.index(word)])
        # Decompress the tallest node if the forest has too few roots.
        while len(row)<len(prefixes):
            idx=max(range(len(row)),key=lambda i:shape(row[i])[1] if isinstance(row[i],tuple) else -1)
            row[idx:idx+1]=list(row[idx])
        sizes=[weight(p)**mix for p in row];total=sum(sizes)
        cuts=[0];cs=[0]
        for a in sizes:cs.append(cs[-1]+a)
        for j in range(1,len(prefixes)):
            z=len(prefixes[j])-len(prefixes[j].rstrip('0'))
            choices=range(cuts[-1]+1,len(row)-(len(prefixes)-j)+1)
            cut=min(choices,key=lambda i:abs(cs[i]-total*j/len(prefixes))+(8 if z+shape(row[i])[0]>5 else 0))
            cuts.append(cut)
        cuts.append(len(row))
        def finish(seq,prefix):
            z0=len(prefix)-len(prefix.rstrip('0'))
            while True:
                @lru_cache(None)
                def fit(i,j,z):
                    if j==i+1:
                        a,h=shape(seq[i]);return (h,seq[i]) if a+z<=6 else (99,None)
                    if z>=6:return 99,None
                    best=99;node=None
                    for m in sorted(range(i+1,j),key=lambda m:abs(2*m-i-j)):
                        lh,l=fit(i,m,z+1)
                        if lh+1>=best:continue
                        rh,r=fit(m,j,0);score=1+max(lh,rh)
                        if score<best:best=score;node=l,r
                    return best,node
                h,node=fit(0,len(seq),z0)
                if node is not None and h+len(prefix)<=38:return node
                # Split only compound phrases, never the primitive PUSH+scalar port.
                available=[i for i,p in enumerate(seq) if isinstance(p,tuple) and p[0]!='push']
                if not available:raise ValueError('no marker-compatible tree')
                idx=available[0] if node is None else max(available,key=lambda i:shape(seq[i])[1])
                seq[idx:idx+1]=list(seq[idx])
        return [finish(row[i:j],pref) for i,j,pref in zip(cuts,cuts[1:],prefixes)]
    grammar.phrase_chunks=split
