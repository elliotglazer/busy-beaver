"""Contiguous straight-line phrases with an actual closed native decoder entry."""
from context import *
from ports import S,ports,paths,bind,mapped,removed,decoder
from intake import ops
from functools import lru_cache
from collections import defaultdict
import random
from grammar import shape as old_shape
from plans import lex

def make_tiles():
    library=defaultdict(list)
    catalog={}
    allowed={'push','copyA','copyH','copyD','cons','incT'}
    # A complete prefix subtree has contiguous addresses and no outside fallthrough
    # except at its exclusive end. Enumerate it directly, avoiding repeated interval scans.
    spans={}
    for i,path in enumerate(paths):
        for k in range(len(path)+1):
            pre=path[:k]
            if pre in spans:spans[pre][1]=i+1
            else:spans[pre]=[i,i+1]
    bylo=defaultdict(list);byhi=defaultdict(list)
    for j,(_,l,h) in bind.items():
        bylo[mapped(l)].append(j);byhi[mapped(h)].append(j+1)
    for pre,(lo,hi) in spans.items():
        if not pre or lo not in bylo or hi not in byhi:continue
        q=decoder(pre)
        if q is None or q==157:continue
        for a in bylo[lo]:
            for b in byhi[hi]:
                word=tuple(ops[a:b])
                if len(word)<2 or len(word)>38 or not set(word)<=allowed or word[-1]=='push' or (a and ops[a-1]=='push'):continue
                if not all(lo<=target<=hi for i in range(lo,hi) if i not in removed for target in S['cfg'][i][1 if S['cfg'][i][0]=='jump' else 2:]):continue
                suffixes=[s[len(pre):] for i,s in enumerate(paths[lo:hi],lo) if i not in removed]
                if not suffixes:continue
                key=f'@{a}/{b}/{pre}'
                shape=(max(len(s)-len(s.lstrip('0')) for s in suffixes),max(map(len,suffixes)))
                catalog[key]=(q,lo,hi,pre,word,shape)
                atoms=tuple(lex(word)[0]);library[atoms[0]].append((atoms,key))
    return library,catalog
library,catalog=make_tiles()

@lru_cache(None)
def shape(node):
    if isinstance(node,str):
        return catalog[node][-1] if node.startswith('@') else old_shape(node)
    a,h=shape(node[0]);b,k=shape(node[1])
    return 1+a,1+max(h,k)


@lru_cache(None)
def portable(name):
    # Some source intervals share an entry that inspects its original parent.
    # Probe several distinct parent addresses before allowing relocation.
    from build import window,I,DEC
    from ports import table
    q0,lo,hi,orig,_,_=catalog[name]
    for suffix in ('00','01','10','11'):
        pre='101010101'+suffix
        for i in range(lo,hi):
            if i in removed:continue
            inst=S['cfg'][i]
            if inst[0] not in ('inc','dec'):continue
            p=pre+paths[i][len(orig):]
            if len(p)>38:return False
            w=window(p);q=q0;h=38-len(pre)
            for _ in range(160):
                if h==0:break
                if not 0<h<47 or q==192:return False
                b=(w>>h)&1;v,d,q=table[q,b]
                if v!=b:w^=1<<h
                h+=d
            if h!=0 or q!=(I if inst[0]=='inc' else DEC)[inst[1]+2]:return False
    return True

def chunks(words,prefixes,seed):
    rng=random.Random(seed)
    ats=lex(words)[0];cuts=[0];k=len(prefixes);n=len(ats)
    if n<k:raise ValueError('few atoms')
    for j in range(1,k):
        ideal=j*n//k
        cuts.append(max(cuts[-1]+1,min(n-(k-j),ideal+rng.randrange(-2,3))))
    cuts.append(n)
    def build(part,p):
        # Give preference to reusable native controls, with a randomized tie order.
        n=len(part);seq=tuple(part)
        tiles=[[] for _ in range(n)]
        for i in range(n):
            atom=part[i]
            tiles[i].append((i+1,atom if atom[0]=='push' else atom[0],1.05+rng.random()*.5))
            for phrase,name in library.get(atom,()):
                end=i+len(phrase)
                if seq[i:end]==phrase and portable(name):
                    tiles[i].append((end,name,rng.uniform(.1,1.6)))
        choices=[None]*(n+1);choices[n]=(0,[])
        for i in reversed(range(n)):
            alternatives=[(c+choices[j][0],[t]+choices[j][1]) for j,t,c in tiles[i]]
            choices[i]=min(alternatives,key=lambda v:v[0])
        arr=choices[0][1]
        def finish(arr):
            @lru_cache(None)
            def rec(i,j,z):
                if j==i+1:
                    lead,h=shape(arr[i])
                    return (h,arr[i]) if lead+z<=6 else (100,None)
                if z>=6:return 100,None
                best=(100,None)
                for k in sorted(range(i+1,j),key=lambda k:abs(2*k-i-j)):
                    lh,l=rec(i,k,z+1)
                    if lh>=best[0]:continue
                    rh,r=rec(k,j,0)
                    if max(lh,rh)+1<best[0]:best=1+max(lh,rh),(l,r)
                return best
            return rec(0,len(arr),len(p)-len(p.rstrip('0')))
        h,t=finish(arr)
        if t is None or h+len(p)>38:raise ValueError('unusable tiling')
        return t
    return [build(ats[a:b],p) for a,b,p in zip(cuts,cuts[1:],prefixes)]
