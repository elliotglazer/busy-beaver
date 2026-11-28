from candidates import gate
from context import *
from plans import lex
from difflib import SequenceMatcher
from intake import ops
import random,sys
import scan as scanner

def local_plans(word,rng):
    a,ae=lex(ops[164:]);b,be=lex(word)
    match=[(i,j,k) for i,j,k in SequenceMatcher(None,a,b,autojunk=False).get_matching_blocks() if k]
    seen=set()
    for trial in range(4000):
        kept=[]
        for i,j,n in match:
            if n<3 and rng.random()<.8:continue
            if n<=12 and rng.random()<.12:continue
            if n<25 and rng.random()<.04:continue
            l=0 if i==j==0 else rng.choice((0,0,1,1,2,3,4))
            r=0 if i+n==len(a) and j+n==len(b) else rng.choice((0,0,1,1,2,3,4))
            if n-l-r>0:kept.append((i+l,j+l,n-l-r))
        prev=(0,0);cuts=[]
        for i,j,k in kept+[(len(a),len(b),0)]:
            x,y=prev
            if (x,y)!=(i,j):
                if x>=i or y>=j:break
                cuts.append((ae[x],ae[i],be[y],be[j]))
            prev=i+k,j+k
        else:
            cs=tuple(cuts)
            if cs and cs not in seen:
                seen.add(cs)
                yield sum(y-x for x,y,_,_ in cs),0,cs

if __name__=='__main__':
    mode,limit,tries,offset=sys.argv[1:]
    scanner.plans=lambda w:local_plans(w,random.Random(int(offset)))
    scanner.scan(mode,int(limit),int(tries),int(offset))
