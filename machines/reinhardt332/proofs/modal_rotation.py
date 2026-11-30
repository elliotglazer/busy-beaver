"""Finite tests of qualified transport with and without transitive role 1."""
from itertools import permutations, product

def neighbors(nodes, perms, source):
    a,c=source
    return {t for t in nodes if any(f[a]==c and f[t[0]]==t[1] for f in perms)}

def fork():
    # R1 is symmetric and serial. Every R1 neighborhood covers all pure values.
    fs=((0,1,2),(0,2,1))
    nodes={(a,f[a]) for a in range(3) for f in fs}
    edges={s:neighbors(nodes,fs,s) for s in nodes}
    for s,ns in edges.items():
        assert {b for b,d in ns}=={0,1,2}
        for t in ns:
            assert s in edges[t]
            # Every binary pure equality test has its truth preserved.
            assert (s[0]==t[0])==(s[1]==t[1])
    origin=(0,0)
    wrapper={y for x,y in edges[origin] if x==1}
    assert wrapper=={1,2}
    assert (1,2) in edges[origin] and origin in edges[(1,1)] and (1,2) not in edges[(1,1)]
    # Closing the component under transitivity invalidates the raw rotation.
    full_component={(s,t) for s,t in product(nodes,repeat=2)}
    broken=[(s,t) for s,t in full_component if (s[0]==t[0])!=(s[1]==t[1])]
    assert ((1,1),(1,2)) in broken
    return len(nodes),len(broken)

def values(mask): return tuple(b for b in range(2) if mask&(1<<b))

def complete_components():
    # Two possible outputs and three possible source representatives. Distinct
    # G2 and G3 rows may vary with the actual source, despite equal visible values.
    vis=(0,0,1)
    rows=tuple(product((1,2,3),repeat=3))
    source_sets=((0,),(1,),(0,1))
    candidates=accepted=uncontrolled=0
    for sources0,sources1 in product(source_sets,repeat=2):
        copies=(sources0,sources1,(2,))
        for g2,g3 in product(rows,repeat=2):
            candidates+=1
            L=[set(),set()]
            for v,b in enumerate(vis):
                for copied in copies[v]: L[b].update(values(g2[copied]))
            J=[set(),set()]
            for i,a in enumerate(vis): J[a].update(values(g3[i]))
            # Read the raw E21 and G2 at the exact witnesses reached by the
            # rotate. The terminal E31 may return any same-class representative.
            good=all((a==b)==(c==d)
                     for i,a in enumerate(vis) for v,b in enumerate(vis)
                     for c in values(g3[i]) for u in copies[v] for d in values(g2[u]))
            if not good: continue
            accepted+=1
            assert all(len(s)==1 for s in J)
            assert all(J[a]==L[a] for a in range(2))
            assert len(J[0]|J[1])==2
            if any(set(values(g2[u]))-J[vis[u]] for u in range(3)):
                uncontrolled+=1
    assert uncontrolled
    return candidates,accepted,uncontrolled

if __name__=='__main__':
    print('nontransitive nodes and added edges violating equality:',fork())
    print('S5 candidates, raw-rotate passes, passes with uncontrolled G2:',complete_components())
