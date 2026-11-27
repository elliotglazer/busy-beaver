"""Compile a finite stack machine to a literal two-way binary one-tape machine."""
import hashlib
import json
from collections import deque
from pathlib import Path
import stack_program as sp

def partition(nodes,key0,key1):
    def number(keys):
        ix={}
        return [ix.setdefault(k,len(ix)) for k in keys]
    cls=number(key0(row) for row in nodes)
    while True:
        nxt=number((cls[i],key1(row,cls)) for i,row in enumerate(nodes))
        if nxt==cls: return cls
        cls=nxt

def shrink_stack(nodes):
    def base(row):
        if row[0]=='halt': return ('halt',)
        return row[:3] if row[0]=='push' else row[:2]
    def targets(row,c):
        ix=3 if row[0]=='push' else 2
        return tuple(c[t] for t in row[ix:])
    c=partition(nodes,base,targets)
    result=[None]*(max(c)+1)
    for i,row in enumerate(nodes): result[c[i]]=base(row)+targets(row,c)
    return result,c

def physical(num,nodes,start):
    width=1+2*num
    edges=[]
    def fresh():
        edges.append(None)
        return len(edges)-1
    def row(i,l,r):
        assert edges[i] is None
        edges[i]=(l,r)
        return i
    cache={}
    def instruction(l,r):
        key=(l,r)
        if key not in cache: cache[key]=row(fresh(),l,r)
        return cache[key]
    def walk(n,d,pc):
        for _ in range(n): pc=instruction((0,d,pc),(1,d,pc))
        return pc
    H=-1
    first=fresh()
    at=[fresh() for _ in nodes]
    origin=[fresh() for _ in nodes]
    def pos(i): return 1+2*nodes[i][1]
    for i,r in enumerate(nodes):
        if r[0]=='halt':
            row(origin[i],(0,1,H),(1,1,H))
            continue
        j=pos(i)
        row(origin[i],(0,-1,walk(width-1,-1,origin[i])),(1,1,walk(j-1,1,at[i])))
    # origin[halt] still must cross all intervening rows before reporting completion.
    for i,r in enumerate(nodes):
        if r[0]=='halt':
            edges[origin[i]]=((0,-1,walk(width-1,-1,origin[i])),(1,1,H))
            row(at[i],(0,1,H),(1,1,H))
            continue
        j=pos(i)
        if r[0]=='push':
            _,_,b,n=r
            after=walk(j,-1,origin[n])
            data=instruction((b,-1,after),(b,-1,after))
            row(at[i],(1,1,data),(1,1,walk(width-1,1,at[i])))
        else:
            _,_,empty,z,o=r
            scan=fresh()
            eback=walk(j-1,-1,origin[empty])
            data=instruction((0,-1,walk(j,-1,origin[z])),(0,-1,walk(j,-1,origin[o])))
            erase=instruction((0,1,data),(0,1,data))
            follow=(1,1,walk(width-1,1,scan))
            row(scan,(0,-1,walk(width-1,-1,erase)),follow)
            row(at[i],(0,-1,eback),follow)
    j=pos(start)
    row(first,(1,1,walk(j-1,1,at[start])),(1,1,walk(j-1,1,at[start])))
    return dense(edges,first)

def dense(edges,start):
    q=[start]
    ix={start:0}
    for i in q:
        for _,_,t in edges[i]:
            if t != -1 and t not in ix: ix[t]=len(q);q.append(t)
    return [tuple((w,d,ix.get(t,-1)) for w,d,t in edges[i]) for i in q]

def mealy_classes(rows):
    # Hopcroft refinement via compact inverse-edge lists, with halt as a final sink.
    from array import array
    n=len(rows)
    heads=[array('i',[-1])*(n+1) for _ in range(2)]
    links=[array('i',[-1])*n for _ in range(2)]
    groups={}
    for i,row in enumerate(rows):
        key=tuple((w,d) for w,d,_ in row)
        groups.setdefault(key,set()).add(i)
        for b,(_,_,j) in enumerate(row):
            if j<0: j=n
            links[b][i]=heads[b][j];heads[b][j]=i
    blocks=list(groups.values())+[{n}]
    cls=array('i',[0])*(n+1)
    for j,B in enumerate(blocks):
        for i in B: cls[i]=j
    pending=set(range(len(blocks)))
    while pending:
        splitter=tuple(blocks[pending.pop()])
        for b in range(2):
            pre={}
            for j in splitter:
                i=heads[b][j]
                while i>=0:
                    pre.setdefault(cls[i],set()).add(i)
                    i=links[b][i]
            for k,X in pre.items():
                B=blocks[k]
                if len(X)==len(B): continue
                B.difference_update(X)
                j=len(blocks);blocks.append(X)
                for i in X: cls[i]=j
                if k in pending or len(X)<=len(B): pending.add(j)
                else: pending.add(k)
    # The sink occurs in a unique class; omit it and densely rename working classes.
    ren={}
    return [ren.setdefault(c,len(ren)) for c in cls[:n]]

def shrink_tm(rows):
    c=mealy_classes(rows)
    out=[None]*(max(c)+1)
    for i,r in enumerate(rows):
        qr=tuple((w,d,c[t] if t>=0 else -1) for w,d,t in r)
        if out[c[i]] is not None: assert out[c[i]]==qr
        out[c[i]]=qr
    return dense(out,c[0]), c

def write(path,rows):
    h=hashlib.sha256()
    with path.open('wb') as f:
        for i,r in enumerate(rows):
            for b,(w,d,t) in enumerate(r):
                line=f"{i} {b} {w} {'R' if d==1 else 'L'} {len(rows) if t<0 else t}\n".encode('ascii')
                h.update(line); f.write(line)
    return h.hexdigest()

def main():
    here=Path(__file__).resolve().parent
    num,src,start,_,_=sp.make()
    nodes,classes=shrink_stack(src)
    raw=physical(num,nodes,classes[start])
    opt,_=shrink_tm(raw)
    report={'stacks':num,'rules':len(sp.rules),'stack_nodes':len(src),'stack_classes':len(nodes),
            'baseline_states':len(raw),'reduced_states':len(opt),
            'baseline_sha256':write(here/'ordinary-baseline.tm',raw),
            'reduced_sha256':write(here/'ordinary-reduced.tm',opt)}
    (here/'build.json').write_bytes((json.dumps(report,indent=2)+'\n').encode())
    print(json.dumps(report,indent=2))

if __name__=='__main__': main()
