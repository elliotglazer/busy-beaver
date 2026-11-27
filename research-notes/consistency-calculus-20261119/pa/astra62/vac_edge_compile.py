"""Reuse unchanged physical contexts and pure donors; freeze arithmetic rows."""
from return_pop_probe import e
from collections import defaultdict,Counter

def compile_source(new,old=e.tree,T=None,variant=0):
    T=dict(e.T if T is None else T)
    groups,paths=e.b.decoder_map(T,old)
    bypath={p:q for q,ps in paths.items()for p in ps}
    donors={};edges=defaultdict(Counter)
    def collect(t,q=84,p=''):
        if p:donors.setdefault(t,q)
        if e.sp.leaf(t):return
        for b in(0,1):
            w,d,z=T[q,b]; edges[b,t[b]][(w,d,z)]+=1
            if(w,d)==(b,1):collect(t[b],z,p+str(b))
    collect(old)
    physical=dict(T);reverse={(T[q,0],T[q,1]):q for q,b in T if b==0 and q!=84}
    fresh=max(q for q,b in T)+1;cache={}
    def emit(t,old_t=None,q=None,p=''):
        nonlocal fresh
        if t==old_t and q is not None:return q
        if t in donors:return donors[t]
        if e.sp.leaf(t):raise ValueError(('No pure donor for changed leaf',t,p))
        key=(t,old_t,q,p)
        if key in cache:return cache[key]
        arcs=[]
        for b in(0,1):
            if old_t is not None and not e.sp.leaf(old_t) and t[b]==old_t[b]:
                arcs.append(T[q,b]);continue
            if e.sp.leaf(t[b]) and t[b] not in donors and edges[b,t[b]]:
                options=edges[b,t[b]].most_common();arcs.append(options[variant%len(options)][0]);continue
            if old_t is not None and not e.sp.leaf(old_t):
                if t[b]==old_t[b]:arcs.append(T[q,b]);continue
                oq=bypath.get(p+str(b))if not e.sp.leaf(old_t[b])else None
                z=emit(t[b],old_t[b],oq,p+str(b))
            else:z=emit(t[b])
            arcs.append((b,1,z))
        arcs=tuple(arcs)
        if arcs in reverse:z=reverse[arcs]
        else:
            z=fresh;fresh+=1;physical[z,0],physical[z,1]=arcs;reverse[arcs]=z
        cache[key]=z;return z
    root=emit(new,old,84,'')
    physical[84,0],physical[84,1]=physical[root,0],physical[root,1]
    seen=set();work=[74]
    while work:
        q=work.pop()
        if q==254 or q in seen:continue
        seen.add(q);work.extend(physical[q,b][2]for b in(0,1))
    return {k:v for k,v in physical.items()if k[0]in seen}


