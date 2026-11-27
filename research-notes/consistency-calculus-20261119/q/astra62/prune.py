"""Support pruning for exact finite ordinary H_Q proofs, including UI and shared MP."""
from collections import deque
from projection import q, ui_term

def prune(fields, refutation=True):
    q.check_fields(fields, require_refutation=refutation)
    rows = []
    pos = 1
    while pos < len(fields):
        end = pos + 1 + fields[pos]
        rule, length = fields[pos+1:pos+3]
        form = fields[pos+3:pos+3+length]
        ann = fields[pos+4+length:end]
        rows.append((rule,form,ann))
        pos = end

    live = {len(rows)-1}
    for i in reversed(range(len(rows))):
        rule, _, ann = rows[i]
        if i in live and rule in (9,10):
            live.add(ann[0])
            if rule == 9:
                live.add(ann[1])

    stream = []
    arena = q.Arena(stream)
    def parse(data, kind):
        start = len(stream)
        stream.extend(data)
        return arena.parse(start,len(stream),kind)

    roots, terms = {}, {}
    for i in sorted(live):
        rule,form,_ = rows[i]
        roots[i] = parse(form,"f")
        if rule == 4:
            terms[i] = parse(ui_term(form),"t")

    nodes = arena.nodes
    edges = [set() for _ in nodes]
    seeds = set()
    for parent,a in enumerate(nodes):
        for child in a.children:
            edges[child].add(parent)
    def equal(u,v):
        edges[u].add(v)
        edges[v].add(u)
    def align(u,v):
        work = [(u,v)]
        while work:
            a,b = work.pop()
            equal(a,b)
            work.extend(zip(nodes[a].children,nodes[b].children,strict=True))
    def skeleton(u,pat):
        work, first = [(u,pat)], {}
        while work:
            j,w = work.pop()
            if isinstance(w,str):
                if w in first:
                    align(first[w],j)
                else:
                    first[w]=j
            else:
                seeds.add(j)
                # q schema patterns here omit numeric binder labels.
                work.extend(zip(nodes[j].children,w[1:],strict=True))
    for i in sorted(live):
        rule,_,ann = rows[i]
        u = roots[i]
        if rule < 4:
            skeleton(u,q.SCHEMAS[rule])
        elif rule == 5:
            skeleton(u,("i",("q",("i","A","B")),("i",("q","A"),("q","B"))))
        elif rule == 6:
            skeleton(u,("i","A",("q","A")))
        elif rule in (7,8):
            work=[u]
            while work:
                j=work.pop()
                seeds.add(j)
                work.extend(nodes[j].children)
        elif rule == 10:
            seeds.add(u)
            align(nodes[u].children[0],roots[ann[0]])
        elif rule == 9:
            major=roots[ann[0]]
            seeds.add(major)
            left,right=nodes[major].children
            align(left,roots[ann[1]])
            align(right,u)
        else:
            quant,target=nodes[u].children
            label=nodes[quant].label
            seeds.update((u,quant))
            work=[(nodes[quant].children[0],target)]
            while work:
                a,b=work.pop()
                s=nodes[a]
                if s.tag=="v" and s.label==label:
                    align(b,terms[i])
                    edges[b].add(a)
                elif s.tag=="q" and s.label==label:
                    align(a,b)
                else:
                    equal(a,b)
                    work.extend(zip(s.children,nodes[b].children,strict=True))
    active=set(seeds)
    work=deque(seeds)
    while work:
        for j in edges[work.popleft()]:
            if j not in active:
                active.add(j)
                work.append(j)
    def emit(u):
        work, result=[u],[]
        while work:
            j=work.pop()
            a=nodes[j]
            if j in active:
                result.append(stream[a.start])
                if a.label is not None:
                    result.append(a.label)
                work.extend(reversed(a.children))
            else:
                result.append(0 if a.kind=="f" else 1)
        return result
    result=[len(live)]
    index={}
    for i in sorted(live):
        rule,_,ann=rows[i]
        form=emit(roots[i])
        if rule==4:
            term=emit(terms[i])
            ann=[len(term),*term]
        elif rule==9:
            ann=[index[ann[0]],index[ann[1]]]
        elif rule==10:
            ann=[index[ann[0]],ann[1]]
        body=[rule,len(form),*form,len(ann),*ann]
        result.extend([len(body),*body])
        index[i]=len(index)
    q.check_fields(result, require_refutation=refutation)
    return result
