"""Enumerate short G-trees seeking a universal trace on finite membership models."""
from functools import cache
from itertools import product,accumulate
import sys

def finite_domains():
    # Ackermann code: the bit positions are exactly the codes of the members.
    from random import Random
    g=Random(1201)
    domains = [list(range(i)) for i in (1,2,3,4,5,7,8,9,11,16)]
    for _ in range(16):
        x={g.randrange(1,1<<10) for _ in range(5)}
        while True:
            grown=x|{i for q in x for i in range(q.bit_length()) if q>>i&1}
            if grown==x:break
            x=grown
        domains.append(sorted(x))
    return domains

domains=finite_domains()
def edges(d):
    return tuple(sum(1<<i for i,x in enumerate(d) if y>>x&1) for y in d)
E=tuple(edges(d) for d in domains)
U=tuple((2**len(d)-1,)*len(d) for d in domains)
# column bitmasks, so convolution(R,S)[i,j] iff intersecting columns
def G(a,b,c):
    return tuple(tuple(m ^ (cj & sum((1<<i) for i,ai in enumerate(aa) if ai&bj)) for bj,cj in zip(bb,cc)) for aa,bb,cc,m in zip(a,b,c,(u[0] for u in U)))
def main():
    layers=[[E]]
    words={E:"E"}
    for n in range(1,8):
        layer=[]
        for i in range(n):
            for j in range(n-i):
                k=n-1-i-j
                for a,b,c in product(layers[i],layers[j],layers[k]):
                    v=G(a,b,c)
                    if v in words:continue
                    words[v]=f"G({words[a]},{words[b]},{words[c]})"
                    if v==U:
                        print("U",n,words[v],flush=True);return
                    layer.append(v)
        print(n,len(layer),flush=True);layers.append(layer)

if __name__=="__main__":main()
