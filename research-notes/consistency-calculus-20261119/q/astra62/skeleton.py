"""Finite-tree Horn skeleton solver. Never unfolds an over-budget conclusion forest."""
from horn import RULES,O,Th,F

class BadSkeleton(ValueError):
    pass

class Equations:
    def __init__(self):
        self.parent=[]
        self.shape=[]
        self.pending=[]

    def node(self,shape=None):
        j=len(self.parent)
        self.parent.append(j)
        self.shape.append(shape)
        return j

    def find(self,j):
        while self.parent[j]!=j:
            j=self.parent[j]
        return j

    def pattern(self,t,scope):
        if isinstance(t,str):
            if t not in scope:
                scope[t]=self.node()
            return scope[t]
        return self.node((t[0],tuple(self.pattern(c,scope) for c in t[1:])))

    def solve(self):
        while self.pending:
            i,j=self.pending.pop()
            a,b=self.find(i),self.find(j)
            if a==b:continue
            left,right=self.shape[a],self.shape[b]
            if left is not None and right is not None:
                if left[0]!=right[0]:raise BadSkeleton("constructor clash")
                self.pending.extend(zip(left[1],right[1]))
            self.parent[b]=a
            if left is None:self.shape[a]=right

    def forest(self,roots,budget):
        todo={j for j in range(len(self.parent)) if self.parent[j]==j}
        values={};sizes={}
        while todo:
            done=[]
            for j in todo:
                tag,children=self.shape[j] or (O[0],())
                kids=tuple(self.find(x) for x in children)
                if all(k in sizes for k in kids):
                    sizes[j]=min(budget+1,1+sum(sizes[k] for k in kids))
                    values[j]=(tag,*(values[k] for k in kids))
                    done.append(j)
            if not done:raise BadSkeleton("occurs check")
            todo.difference_update(done)
        starts=[self.find(j) for j in roots]
        if sum(sizes[j] for j in starts)>budget:raise BadSkeleton("expansion budget")
        return [values[j] for j in starts]

def rebuild(skeleton,budget,target=Th(F)):
    if not skeleton or budget<1:raise BadSkeleton("empty or invalid budget")
    eq=Equations();roots=[]
    for i,(rule,refs) in enumerate(skeleton):
        if type(rule)!=int or not 0<=rule<len(RULES):raise BadSkeleton("rule")
        _,head,body=RULES[rule]
        if len(body)!=len(refs):raise BadSkeleton("premise count")
        if any(type(j)!=int or not 0<=j<i for j in refs):raise BadSkeleton("back reference")
        scope={};roots.append(eq.pattern(head,scope))
        for t,j in zip(body,refs):
            eq.pending.append((eq.pattern(t,scope),roots[j]))
    if target is not None:
        eq.pending.append((roots[-1],eq.pattern(target,{})))
    eq.solve()
    conclusions=eq.forest(roots,budget)
    return [(rule,h,refs) for (rule,refs),h in zip(skeleton,conclusions)]

def erase(cert):
    return [(rule,tuple(refs)) for rule,_,refs in cert]
