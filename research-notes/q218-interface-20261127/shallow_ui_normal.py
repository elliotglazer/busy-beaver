"""Normalize all UI annotations of an ordinary G proof, retaining its exact compacted endpoints."""
from normalized_proof import annotation,labels,read_ast,q


def relabel(tree,lookup):
    todo,stack = [(tree,False)],[]
    while todo:
        node,done = todo.pop()
        tag = node[0]
        if tag == "v":
            stack.append(q.Var(lookup[node[1]]))
            continue
        if tag in ("z","f"):
            stack.append(node)
            continue
        children = node[2:] if tag == "q" else node[1:]
        if not done:
            todo.append((node,True))
            todo.extend((kid,False) for kid in reversed(children))
        else:
            kids = stack[-len(children):]
            del stack[-len(children):]
            stack.append(q.All(lookup[node[1]],kids[0]) if tag == "q" else (tag,*kids))
    return stack[0]


def substitute(tree,x,t):
    todo,stack = [(tree,False)],[]
    while todo:
        node,done = todo.pop()
        tag = node[0]
        if tag == "v":
            stack.append(t if node[1] == x else node)
            continue
        if tag in ("z","f") or (tag == "q" and node[1] == x):
            stack.append(node)
            continue
        children = node[2:] if tag == "q" else node[1:]
        if not done:
            todo.append((node,True))
            todo.extend((kid,False) for kid in reversed(children))
        else:
            kids = stack[-len(children):]
            del stack[-len(children):]
            stack.append(q.All(node[1],kids[0]) if tag == "q" else (tag,*kids))
    return stack[0]


def same(a,b):
    return a is b or q.tokens(a) == q.tokens(b)


def shallow(t):
    return t[0] in ("z","v") or (t[0] in ("s","+","*") and all(c[0] == "v" for c in t[1:]))


class Printer:
    def __init__(self,fresh):
        self.rows,self.next = [],fresh

    def new_label(self):
        v = self.next
        self.next += 1
        return v

    def put(self,k,a,refs=()):
        self.rows.append((k,a,list(refs)))
        return len(self.rows)-1

    def at(self,j):
        return self.rows[j][1]

    def mp(self,m,n):
        a = self.at(m)
        assert a[0] == "i" and same(a[1],self.at(n))
        return self.put(9,a[2],(m,n))

    def compose(self,p,r):
        # From U -> B and B -> C obtain U -> C using ordinary K/S and MP.
        _,u,b = self.at(p)
        _,v,c = self.at(r)
        assert same(b,v)
        i = q.Imp
        lift = self.mp(self.put(0,i(self.at(r),i(u,self.at(r)))),r)
        s = self.put(1,i(self.at(lift),i(self.at(p),i(u,c))))
        return self.mp(self.mp(s,lift),p)

    def instance(self,a,t):
        _,u,expected = a
        _,x,body = u
        if shallow(t):
            return self.put(4,a,annotation(t))
        h = self.new_label()
        current = substitute(body,x,q.Var(h))
        if same(current,body):
            return self.put(4,a,annotation(q.Z))
        p = self.put(4,q.Imp(u,current),annotation(q.Var(h)))
        todo = [(h,t)]
        while todo:
            v,node = todo.pop()
            if node[0] in ("z","v"):
                s = node
            else:
                fresh = [self.new_label() for _ in node[1:]]
                s = (node[0],*(q.Var(j) for j in fresh))
                todo.extend(reversed(list(zip(fresh,node[1:]))))
            prev = self.at(p)
            qu,qa = q.All(v,u),q.All(v,current)
            lifted = self.put(10,q.All(v,prev),(p,v))
            qk = self.put(5,q.Imp(self.at(lifted),q.Imp(qu,qa)))
            right = self.mp(qk,lifted)
            vac = self.put(6,q.Imp(u,qu))
            universal = self.compose(vac,right)
            current = substitute(current,v,s)
            ui = self.put(4,q.Imp(qa,current),annotation(s))
            p = self.compose(universal,ui)
        assert same(self.at(p),q.Imp(u,expected))
        return p


def transform(rows):
    q.check_fields(q.proof_fields(rows),require_refutation=False)
    found,terms = set(range(4)),{}
    for j,(k,a,ann) in enumerate(rows):
        found.update(labels(a))
        if k == 4:
            terms[j] = read_ast(ann[1:],"t")
            found.update(labels(terms[j]))
    rename = {v:i for i,v in enumerate(sorted(found))}
    out,images = Printer(len(rename)),[]
    for j,(k,a,ann) in enumerate(rows):
        target = relabel(a,rename)
        if k == 4:
            i = out.instance(target,relabel(terms[j],rename))
        else:
            if k == 9:
                data = [images[h] for h in ann]
            elif k == 10:
                data = [images[ann[0]],rename[ann[1]]]
            else:
                data = ann
            i = out.put(k,target,data)
        images.append(i)
    q.check_fields(q.proof_fields(out.rows),require_refutation=False)
    return out.rows,images,rename,out.next
