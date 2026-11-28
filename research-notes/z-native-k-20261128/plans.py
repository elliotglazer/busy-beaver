from context import *
from difflib import SequenceMatcher
from functools import lru_cache
from itertools import combinations
from intake import ops
from ports import mapped,bind,pieces

def lex(word):
    seq=[]; ends=[0]
    for op in word:
        if seq and seq[-1]==('push',):seq[-1]=('push',op)
        else:seq.append((op,))
    for x in seq:ends.append(ends[-1]+len(x))
    return seq,ends

def plans(word,max_keep=3):
    old=ops[164:];a,ae=lex(old);b,be=lex(word)
    initial=next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),len(a))
    end=next((i for i,(x,y) in enumerate(zip(reversed(a),reversed(b))) if x!=y),len(a))
    middle=[]
    for i in range(initial,len(a)-end):
        for j in range(initial,len(b)-end):
            if a[i]!=b[j] or (i>initial and j>initial and a[i-1]==b[j-1]):continue
            n=0
            while i+n<len(a)-end and j+n<len(b)-end and a[i+n]==b[j+n]:n+=1
            if n>=4:middle.append((i,j,n))
    @lru_cache(None)
    def forest(l,r):return pieces(mapped(bind[164+l][1]),mapped(bind[163+r][2]))
    found=set()
    def make(left,right,active):
        groups=[(0,0,left),*active,(len(a)-right,len(b)-right,right)]
        cuts=[];pen=0
        for (x,y,n),(i,j,_) in zip(groups,groups[1:]):
            x+=n;y+=n
            if x>=i or y>=j:return
            roots=forest(ae[x],ae[i])
            if len(roots)>j-y:return
            pen+=sum(1 for p in roots if len(p)>13)
            cuts.append((ae[x],ae[i],be[y],be[j]))
        cuts=tuple(cuts)
        if cuts in found:return
        found.add(cuts)
        return sum(r-l for l,r,_,_ in cuts),pen,cuts
    # Adjacent near-matches at several points are kept in the native decoder.
    for left in sorted(set(max(0,initial-k) for k in (0,1,2,3,4))):
        for right in sorted(set(max(0,end-k) for k in (0,1,2,3))):
            for keep in range(max_keep):
                for seq in combinations(middle,keep):
                    ans=make(left,right,seq)
                    if ans:yield ans
