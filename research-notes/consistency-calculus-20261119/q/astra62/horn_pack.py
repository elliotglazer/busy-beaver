"""Reproducible compact clause payload. The matcher/interpreter cost is separate."""
from collections import Counter
from itertools import count
import hashlib,heapq,json
from pathlib import Path
from horn import ARITY,RULES

def gamma(n):
    s=bin(n)[2:]
    return "0"*(len(s)-1)+s

def canonical(lengths):
    ordered=sorted(range(len(lengths)),key=lambda i:(lengths[i],i))
    word=0;prev=0;out={}
    for i in ordered:
        word<<=lengths[i]-prev
        out[i]=format(word,"0%db"%lengths[i])
        prev=lengths[i];word+=1
    return out

def canon_rules():
    symbols=list(ARITY)
    flat=[]
    for _,con,prem in RULES:
        names={}
        seq=[]
        def walk(a):
            if isinstance(a,str):
                if a not in names: names[a]=len(names)
                seq.append(len(symbols)+names[a])
            else:
                seq.append(symbols.index(a[0]))
                for b in a[1:]: walk(b)
        for a in (con,*prem): walk(a)
        flat.append((len(prem),seq))
    return flat

def pack():
    flat=canon_rules()
    weights=Counter(i for _,seq in flat for i in seq)
    heap=[];uid=count()
    for i,w in weights.items(): heapq.heappush(heap,(w,next(uid),[i]))
    lengths=[0]*len(weights)
    while len(heap)>1:
        a,_,x=heapq.heappop(heap);b,_,y=heapq.heappop(heap)
        for j in x+y:lengths[j]+=1
        heapq.heappush(heap,(a+b,next(uid),x+y))
    code=canonical(lengths)
    bits=gamma(len(ARITY))+gamma(len(lengths)-len(ARITY))+gamma(len(flat))
    bits+="".join(gamma(a+1) for a in ARITY.values())
    bits+="".join(gamma(x) for x in lengths)
    header=len(bits)
    for degree,seq in flat: bits+=format(degree,"02b")+"".join(code[i] for i in seq)
    return bits,header

def unpack(bits):
    pos=0
    def get(n):
        nonlocal pos
        out=bits[pos:pos+n]
        assert len(out)==n
        pos+=n
        return out
    def gam():
        z=0
        while get(1)=="0":z+=1
        return int("1"+get(z),2)
    ns,nv,nr=gam(),gam(),gam()
    ranks=[gam()-1 for _ in range(ns)]+[0]*nv
    dec={v:k for k,v in canonical([gam() for _ in ranks]).items()}
    out=[]
    for _ in range(nr):
        deg=int(get(2),2);todo=deg+1;seq=[]
        while todo:
            s=get(1)
            while s not in dec:s+=get(1)
            i=dec[s];seq.append(i);todo+=ranks[i]-1
        out.append((deg,seq))
    assert pos==len(bits)
    return out

def main():
    bits,header=pack()
    assert unpack(bits)==canon_rules()
    raw=int(bits+"0"*((-len(bits))%8),2).to_bytes((len(bits)+7)//8,"big")
    Path(__file__).with_name("horn-rules.bin").write_bytes(raw)
    print(json.dumps(dict(clauses=len(RULES),total_bits=len(bits),header_bits=header,bytes_padded=len(raw),sha256=hashlib.sha256(raw).hexdigest(),decoded_rules_match=True)))
if __name__=="__main__":main()
