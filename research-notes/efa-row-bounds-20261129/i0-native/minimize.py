"""Minimize a partially specified deterministic transition table.

Only rows in the independent decoder and runtime coverage certificate constrain
the result. Every constrained row is checked against the final quotient.
"""
from collections import deque
def minimize(rows,used):
    reachable=[0];seen={0}
    for q in reachable:
        for b in range(2):
            if (q,b) not in used:continue
            t=rows[q][b][2]
            if t>=0 and t not in seen:reachable.append(t);seen.add(t)
    # First collapse exact bisimulation including the status of missing rows.
    sigma={q:q for q in reachable};sigma[-1]=-1
    while True:
        seen={};ns={-1:-1}
        for q in reachable:
            key=tuple((*rows[q][b][:2],sigma[rows[q][b][2]]) if (q,b) in used else None for b in range(2))
            ns[q]=seen.setdefault(key,q)
        if ns==sigma:break
        sigma=ns
    root=sigma[0]
    defs={q:[(*rows[q][b][:2],sigma[rows[q][b][2]]) if (q,b) in used else None for b in range(2)] for q in set(sigma.values()) if q>=0}
    representative={q:q for q in defs}
    def find(q):
        while q>=0 and representative[q]!=q:q=representative[q]
        return q
    # Missing arms are wildcards. Coalescing two states may require recursively
    # coalescing their successors; roll back the entire trial on any conflict.
    def merge(i,j):
        stack=[(i,j)];undo=[];edits=[]
        while stack:
            i,j=stack.pop();i,j=find(i),find(j)
            if i==j:continue
            if i<0 or j<0:break
            if i>j:i,j=j,i
            x,y=defs[i],defs[j]
            if any(a and b and a[:2]!=b[:2] for a,b in zip(x,y)):break
            undo.append(j);representative[j]=i
            for k,(a,b) in enumerate(zip(x,y)):
                if a and b:stack.append((a[2],b[2]))
                elif b:edits.append((i,k,x[k]));x[k]=b
        else:return True
        for i,k,old in reversed(edits):defs[i][k]=old
        for j in reversed(undo):representative[j]=j
        return False
    keys=sorted(defs,key=lambda i:(sum(v is not None for v in defs[i]),i))
    for p,i in enumerate(keys):
        if find(i)!=i:continue
        for j in keys[p+1:]:
            if find(j)==j and find(i)!=j:merge(i,j)
    def mapped(q):return -1 if q<0 else find(sigma[q])
    order=[mapped(0)];number={order[0]:0};out=[]
    for state in order:
        pair=[]
        for b,a in enumerate(defs[state]):
            w,d,t=a if a else (b,1,state);q=find(t)
            if q>=0 and q not in number:number[q]=len(order);order.append(q)
            pair.append((w,d,-1 if q<0 else number[q]))
        out.append(pair)
    assert all(out[number[mapped(q)]][b]==(w,d,-1 if t<0 else number[mapped(t)]) for q in reachable for b,(w,d,t) in enumerate(rows[q]) if (q,b) in used)
    return out,{q:number[mapped(q)] for q in reachable}

