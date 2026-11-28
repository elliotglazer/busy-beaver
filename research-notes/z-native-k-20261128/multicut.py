"""Rebuild the native address tree around disjoint straight-line replacement intervals.
The decoder and register ports come from the pinned Z352 build.
"""
from context import DONOR
from build import table, ports, paths, S, bind, mapped, pieces, removed
from grammar import phrase_chunks
from intake import ops

def emit(word, cuts, seed, full=True):
    old = ops[164:]
    saved_old = saved_new = 0
    ranges = []
    for a,b,c,d in cuts:
        assert saved_old <= a < b <= len(old)
        assert saved_new <= c < d <= len(word)
        assert old[saved_old:a] == word[saved_new:c]
        for seq,start,end in [(old,a,b),(word,c,d)]:
            assert start == 0 or seq[start-1] != 'push'
            assert seq[end-1] != 'push'
        ranges.append((mapped(bind[164+a][1]),mapped(bind[163+b][2]),word[c:d]))
        saved_old,saved_new=b,d
    assert old[saved_old:] == word[saved_new:]
    oldroot = 193
    t = {(oldroot if q==157 else q,b):v for (q,b),v in table.items()}
    pool = {(t[q,0],t[q,1]):q for q,b in t if b==0 and q!=oldroot}
    free = 194
    def state(b0,b1):
        nonlocal free
        key=b0,b1
        if key not in pool:
            pool[key]=free
            t[free,0],t[free,1]=key
            free+=1
        return pool[key]
    def oldafter(p):
        q=oldroot
        for c in p:
            b=int(c=='0')
            w,d,u=t[q,b]
            if (w,d)!=(b,-1):
                q=oldroot
                for _ in p: q=state((0,1,q),(1,1,q))
                return q
            q=u
        return q
    portmap={op:vals[0] for op,vals in ports.items()}
    _,l,h=bind[5]
    portmap['incT']=(17,5,mapped(l),mapped(h),paths[mapped(l)],True)
    expected={}
    entries={}
    roots={}
    layouts=list(seed) if isinstance(seed,(list,tuple)) else [seed+i for i in range(len(ranges))]
    assert len(layouts)==len(ranges)
    for index,(lo,hi,segment) in enumerate(ranges):
        if layouts[index]>=20000:
            from tiles import catalog, chunks
        else:
            catalog={};chunks=phrase_chunks
        blocks=[]
        def lay(tree,p):
            if isinstance(tree,str):
                if tree in catalog:
                    q,l,h,orig,sequence,_=catalog[tree]
                    if full:
                        places={i:p+paths[i][len(orig):] for i in range(l,h) if i not in removed}
                        blocks.append((sequence,h,places))
                    return q
                q,_,l,h,orig,closed=portmap[tree]
                assert closed
                if not full:
                    return state((0,1,17),(1,1,17)) if tree=='incT' else q
                places={i:p+paths[i][len(orig):] for i in range(l,h) if i not in removed}
                blocks.append(((tree,),h,places))
                return state((0,1,17),(1,1,17)) if tree=='incT' else q
            left=lay(tree[0],p+'0')
            right=lay(tree[1],p+'1')
            return state((0,-1,right),(1,-1,left))
        prefixes=pieces(lo,hi)
        if len(prefixes)>len(segment):
            raise ValueError('too few operations for native roots')
        trees=chunks(segment,prefixes,layouts[index])
        if len(trees)!=len(prefixes): raise ValueError('native roots')
        for p,tree in zip(prefixes,trees):
            roots[p]=lay(tree,p)
        if not full:continue
        assert [op for seq,h,places in blocks for op in seq]==segment
        entries[lo]=next(iter(blocks[0][2].values()))
        for k,(op,h,places) in enumerate(blocks):
            advance=next(iter(blocks[k+1][2].values())) if k+1<len(blocks) else paths[hi]
            targets={**places,h:advance}
            for i,p in places.items():
                inst=S['cfg'][i]
                n=1 if inst[0]=='jump' else 2
                assert p not in expected
                expected[p]=inst[:n],[targets[j] for j in inst[n:]]
    def splice(p):
        if p in roots:return roots[p]
        if not any(k.startswith(p) for k in roots):return oldafter(p)
        l=splice(p+'0')
        r=splice(p+'1')
        return state((0,-1,r),(1,-1,l))
    new=splice('')
    t[157,0],t[157,1]=t[new,0],t[new,1]
    if not full:return t,{}
    for i,p in enumerate(paths):
        if i in removed or any(l<=i<h for l,h,_ in ranges):continue
        inst=S['cfg'][i]
        n=1 if inst[0] in ('jump','halt') else 2
        assert all(not any(l<j<h for l,h,_ in ranges) for j in inst[n:])
        assert p not in expected
        expected[p]=inst[:n],[entries.get(j,paths[j]) for j in inst[n:]]
    return t,expected
