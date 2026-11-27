"""Prune logical syntax by globally interned unlabeled formula shapes."""
from projection import q

def normalize(rows):
    stream=[]
    arena=q.Arena(stream)
    def parse(fields):
        start=len(stream)
        stream.extend(fields)
        return arena.parse(start,len(stream),"f")
    roots=[parse(q.tokens(f)) for _,f,_ in rows]
    facts=[parse(q.tokens(f)) for f in (*q.Q_AXIOMS,*q.EQ_AXIOMS)]
    shapes={}
    ids=[]
    olddepth=[]
    for node in arena.nodes:
        if node.kind=="t":
            ids.append(-1)
            olddepth.append(0)
            continue
        children=node.children if node.tag in ("i","q") else ()
        key=(node.tag,*(ids[j] for j in children))
        ids.append(shapes.setdefault(key,len(shapes)))
        olddepth.append(1+max((olddepth[j] for j in children),default=0))
    def mark(starts,depth):
        seen=set()
        pending=[(j,0) for j in starts]
        while pending:
            j,d=pending.pop()
            a=arena.nodes[j]
            if a.tag in ("i","q"):
                seen.add(ids[j])
                if depth is None or d<depth:
                    pending.extend((c,d+1) for c in a.children)
        return seen
    fixed=mark(facts,None)
    marked=mark(roots,2)|fixed
    depth=[]
    for j,a in enumerate(arena.nodes):
        if a.tag in ("i","q") and ids[j] in marked:
            depth.append(1+max(depth[c] for c in a.children))
        else:
            depth.append(1)
    def tokens(root):
        data=[]
        todo=[root]
        while todo:
            a=arena.nodes[j:=todo.pop()]
            if a.tag not in ("i","q"):
                data.extend(stream[a.start:a.end])
            elif ids[j] not in marked:
                data.append(0)
            else:
                data.append(2 if a.tag=="i" else 3)
                if a.tag=="q":
                    data.append(a.label)
                todo.extend(reversed(a.children))
        return data
    result=[len(rows)]
    for (rule,_,ann),root in zip(rows,roots):
        ft=tokens(root)
        body=[rule,len(ft),*ft,len(ann),*ann]
        result.extend([len(body),*body])
    stats=dict(shapes=len({ids[j] for j in roots}),fixed=len(fixed),
               marked=len(marked),depth=max(depth[j] for j in roots),
               original_depth=max(olddepth[j] for j in roots))
    assert stats["depth"]<=stats["marked"]+1<=7*stats["shapes"]+len(fixed)+1
    h=stats["depth"]-1
    source_nodes=sum(1 for a in arena.nodes[:roots[-1]+1] if a.kind=="f")
    assert h*(h+1)//2<=7*source_nodes+len(fixed)*h
    return result,stats

def check():
    import check_horn as h
    import json
    from pathlib import Path
    from contextlib import redirect_stdout
    from io import StringIO
    samples=[]
    old=h.compile_rows
    def collect(rows):
        samples.append(rows)
        return old(rows)
    h.compile_rows=collect
    with redirect_stdout(StringIO()):
        h.test()
    h.compile_rows=old
    a=q.Eq(q.Var(7),q.Z)
    for i in range(200):
        a=q.All(50+i,a)
    b=q.Eq(q.Succ(q.Z),q.Z)
    for i in range(200):
        b=q.All(50+i,b)
    samples.extend([[(0,q.Imp(a,q.Imp(q.F,a)),[])],
                    [h.ui(a,7,q.Succ(q.Z),b)]])
    cases=[]
    for rows in samples:
        original=q.proof_fields(rows)
        q.check_fields(original,require_refutation=False)
        out,stats=normalize(rows)
        q.check_fields(out,require_refutation=False)
        assert q.encode_fields(out).bit_length()<=q.encode_fields(original).bit_length()
        cases.append(stats)
    report={"prefixes":len(samples),"source_rules":sorted({r for rows in samples for r,_,_ in rows}),
            "deep_K":cases[-2],"deep_UI":cases[-1],"full_B_equivalence":False}
    Path(__file__).with_name("shape-collapse-receipt.json").write_text(json.dumps(report,indent=2)+"\n")
    print(report)
if __name__=="__main__":
    check()
