"""An exact ordinary-G proof printer separating bound labels from arbitrary UI-term labels."""
from general_ui import q


def bound(i):
    return i if i < 4 else 2*i+2


def free(i):
    return 8*i+7


def read_ast(fields,sort):
    venue = q.Arena(fields)
    root = venue.parse(0,len(fields),sort)
    trees = []
    for n in venue.nodes:
        kids = tuple(trees[j] for j in n.children)
        trees.append((n.tag,n.label,*kids) if n.tag in ("q","v") else (n.tag,*kids))
    return trees[root]


def labels(a):
    todo = [a]
    while todo:
        item = todo.pop()
        tag = item[0]
        if tag in ("q","v"):
            yield item[1]
            todo.extend(item[2:])
        else:
            todo.extend(item[1:])


def normalized(a,rename):
    # enter/exit events maintain lexical binding counts, including repeated binders.
    events,bodies,active = [("visit",a)],[],{}
    while events:
        phase,item = events.pop()
        tag = item[0]
        if phase == "join":
            count = len(item)-1
            kids = bodies[-count:]
            del bodies[-count:]
            bodies.append((tag,*kids))
        elif phase == "exit":
            j = item[1]
            active[j] -= 1
            bodies.append(q.All(bound(rename[j]),bodies.pop()))
        elif tag == "q":
            j = item[1]
            active[j] = active.get(j,0)+1
            events.extend((("exit",item),("visit",item[2])))
        elif tag == "v":
            j = item[1]
            bodies.append(q.Var((bound if active.get(j) else free)(rename[j])))
        elif len(item) == 1:
            bodies.append(item)
        else:
            events.append(("join",item))
            events.extend(("visit",kid) for kid in reversed(item[1:]))
    assert len(bodies) == 1
    return bodies[0]


def annotation(t):
    ts = q.tokens(t)
    return [len(ts),*ts]


def transform(rows):
    q.check_fields(q.proof_fields(rows),require_refutation=False)
    found = set(range(4))
    terms = {}
    for j,(rule,a,ann) in enumerate(rows):
        found.update(labels(a))
        if rule == 4:
            terms[j] = read_ast(ann[1:],"t")
            found.update(labels(terms[j]))
    rename = {v:i for i,v in enumerate(sorted(found))}
    out,images = [],[]
    for j,(rule,a,ann) in enumerate(rows):
        target = normalized(a,rename)
        if rule == 10:
            premise,old = ann
            source = out[images[premise]][1]
            o,e = free(rename[old]),bound(rename[old])
            first = len(out)
            u = q.All(o,source)
            body = target[2]
            out.extend([(10,u,[images[premise],o]),
                        (4,q.Imp(u,body),annotation(q.Var(e))),
                        (9,body,[first+1,first]),
                        (10,target,[first+2,e])])
        else:
            if rule == 9:
                data = [images[k] for k in ann]
            elif rule == 4:
                data = annotation(normalized(terms[j],rename))
            else:
                data = list(ann)
            out.append((rule,target,data))
        images.append(len(out)-1)
    q.check_fields(q.proof_fields(out),require_refutation=False)
    return out,images,rename
