"""Price disjoint axis codes for pair, d, and constants, with single-node global equality."""
from collections import Counter
from pathlib import Path
import hashlib
import json
import random
from cartesian_pa import HERE,e,sp,schemas
from tagged_cartesian import old_G
from horn_source import layout

def cn(a,b):return (a+b)*(a+b+1)//2+b

def word(t,par):
    A,B,axis,fixed,offset=par
    if isinstance(t,str):return [t]
    if old_G(t):
        return word(t[1][1],par)+word(t[1][2],par)+['G']
    left=word(t[1],par)
    if t[0]=='Aux':
        assert t[2]=='T'
        moving=left+['inc']*offset
        const=['T']+['inc']*fixed
        return (const+moving if axis=='x' else moving+const)+['Aux']
    right=word(t[2],par)
    if t[0]=='J':
        return left+['inc']*A+right+['inc']*B+['Aux']
    return left+right+[t[0]]

def literal(n):
    # Exact constant emitter, balancing increment runs in reusable units of five.
    chunks=[sp.serial([('CI',1)]*min(5,n-i)) for i in range(0,n,5)]
    return sp.serial([e.mac['Z']]+chunks)

def free_codes(par):
    A,B,axis,fixed,offset=par
    free=[]
    for z in range(1,40):
        for b in range(z+1):
            a=z-b
            if a>=A and b>=B:continue
            if axis=='x' and a==fixed and b>=offset:continue
            if axis=='y' and b==fixed and a>=offset:continue
            free.append(4*cn(a,b)+1)
    return sorted(free)

def prepare(rows,par):
    words={k:word(t,par) for k,t in rows.items()}
    mac={'a':e.mac['a'],'b':e.mac['b'],'c':e.mac['c'],'I':e.mac['I'],'C':e.mac['Q'],
         'G':e.mac['E'],'Aux':e.mac['R'],'T':e.mac['Z'],'F':e.mac['F'],'inc':('CI',1)}
    counts=Counter(x for w in words.values() for x in w if x not in mac)
    nums=free_codes(par)
    if len(nums)<len(counts):return None
    codes=dict(zip(sorted(counts,key=lambda x:(-counts[x],x)),nums))
    mac.update({k:literal(n) for k,n in codes.items()})
    count=sum(sp.size(mac[x]) for w in words.values() for x in w)
    return count,words,mac,codes

def main():
    rows=schemas()
    candidates=[]
    for A in range(4):
        for B in range(4):
            for axis,sz in [('x',A),('y',B)]:
                for fixed in range(sz):
                    for offset in range(5):
                        par=A,B,axis,fixed,offset
                        r=prepare(rows,par)
                        if r is not None:candidates.append((r[0],par))
    best=None
    for count,par in sorted(candidates)[:16]:
        _,words,mac,codes=prepare(rows,par)
        rng=random.Random(191423)
        for i in range(8):
            t,order=layout(words.values(),mac,rng)
            score=(len(sp.nodes(t)),sp.metrics(t)['maximum_depth'])
            if best is None or score<best[0]:
                best=score,t,order,i,par,codes,words
    _,emit,order,i,par,codes,words=best
    tree=sp.apply_closed_splices(e.tree,{(503,2258):emit,(2258,3658):e.mac['Z']})
    raw=e.s.compact(e.s.sites(tree))
    (HERE/'cartesian-axes.sites.json').write_bytes(raw)
    out=dict(encoding=par,codes=codes,variants=len(candidates),layout_trials=128,seed=191423,
             cheapest_instruction_options=sorted(candidates)[:5],
             order=[next(k for k,w in words.items() if w==v) for v in order],
             trial=i,emitter=sp.metrics(emit),whole=sp.metrics(tree),sha256=hashlib.sha256(raw).hexdigest())
    (HERE/'cartesian-axes.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out['encoding'],out['codes'],out['emitter'],out['whole'],out['sha256'])

if __name__=='__main__':main()
