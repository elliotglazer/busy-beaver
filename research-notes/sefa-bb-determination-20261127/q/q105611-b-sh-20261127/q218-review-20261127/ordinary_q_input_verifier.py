"""Uncapped, iterative checker for ordinary Q G_gamma proof inputs.

Only supplied syntax is checked. No truth oracle, logical depth bound or host
recursion is used. This is a deterministic verifier, not a blank proof search.
"""
from pathlib import Path
import importlib.util

class BadProof(ValueError):
    pass

# Distinct term and formula node tags.
VAR,ZERO,SUCC,ADD,MUL,FALSE,EQ,IMP,ALL=range(9)

class Arena:
    def __init__(self):
        self.nodes=[]
    def node(self,tag,*args):
        item=(tag,)+args
        # A linear search avoids relying on hash-table worst-case complexity.
        for i,old in enumerate(self.nodes):
            if old==item:
                return i
        self.nodes.append(item)
        return len(self.nodes)-1
    def free_in(self,a,x):
        todo=[a]
        while todo:
            r=self.nodes[todo.pop()]
            if r[0]==VAR:
                if r[1]==x: return True
            elif r[0] in (ZERO,FALSE):
                continue
            elif r[0]==ALL:
                if r[1]!=x: todo.append(r[2])
            else:
                todo.extend(r[1:])
        return False
    def term_labels(self,a):
        labels=[]; todo=[a]
        while todo:
            r=self.nodes[todo.pop()]
            if r[0]==VAR:
                if r[1] not in labels: labels.append(r[1])
            elif r[0]!=ZERO: todo.extend(r[1:])
        return labels
    def substitute_matches(self,a,x,t,out):
        labels=self.term_labels(t); todo=[(a,out)]
        while todo:
            u,v=todo.pop(); r=self.nodes[u]; s=self.nodes[v]; tag=r[0]
            if tag==VAR:
                if v!=(t if r[1]==x else u): return False
                continue
            if tag in (ZERO,FALSE):
                if u!=v: return False
                continue
            if s[0]!=tag: return False
            if tag==ALL:
                if r[1]!=s[1]: return False
                if r[1]==x:
                    if u!=v: return False
                else:
                    if r[1] in labels and self.free_in(r[2],x): return False
                    todo.append((r[2],s[2]))
            else:
                todo.extend(zip(r[1:],s[1:]))
        return True
    def pattern(self,pat,a):
        todo=[(pat,a)]; env={}
        while todo:
            p,u=todo.pop()
            if isinstance(p,str):
                if p in env:
                    if env[p]!=u: return False
                else: env[p]=u
            else:
                r=self.nodes[u]
                if r[0]!=p[0] or len(r)!=len(p): return False
                todo.extend(zip(p[1:],r[1:]))
        return True

def parse(ar,xs,start,end,kind):
    """Read precisely one explicit prefix tree; kind is 't' or 'f'."""
    cursor=start; tasks=[("read",kind)]; roots=[]
    def get():
        nonlocal cursor
        if cursor>=end: raise BadProof("truncated syntax")
        v=xs[cursor];cursor+=1;return v
    while tasks:
        job=tasks.pop()
        if job[0]=="build":
            tag,label,arity=job[1:]
            if arity>len(roots): raise BadProof("syntax stack")
            children=roots[-arity:] if arity else []
            if arity: del roots[-arity:]
            roots.append(ar.node(tag,*( ([label]+children) if label is not None else children )))
            continue
        typ=job[1];tag=get()
        if typ=="t":
            if tag==0: roots.append(ar.node(VAR,get()));continue
            if tag==1: roots.append(ar.node(ZERO));continue
            if tag==2: out,label,kids=SUCC,None,("t",)
            elif tag in (3,4): out,label,kids=(ADD if tag==3 else MUL),None,("t","t")
            else: raise BadProof("term tag")
        else:
            if tag==0: roots.append(ar.node(FALSE));continue
            if tag==1: out,label,kids=EQ,None,("t","t")
            elif tag==2: out,label,kids=IMP,None,("f","f")
            elif tag==3: out,label,kids=ALL,get(),("f",)
            else: raise BadProof("formula tag")
        tasks.append(("build",out,label,len(kids)))
        for child in reversed(kids): tasks.append(("read",child))
    if cursor!=end or len(roots)!=1: raise BadProof("syntax trailing data")
    return roots[0]

def fixed_axioms(ar):
    v=lambda i: ar.node(VAR,i)
    z=ar.node(ZERO); f=ar.node(FALSE)
    su=lambda a: ar.node(SUCC,a)
    add=lambda a,b: ar.node(ADD,a,b)
    mul=lambda a,b: ar.node(MUL,a,b)
    eq=lambda a,b: ar.node(EQ,a,b)
    imp=lambda a,b: ar.node(IMP,a,b)
    all_=lambda x,a: ar.node(ALL,x,a)
    neg=lambda a: imp(a,f)
    ex=lambda x,a: neg(all_(x,neg(a)))
    def close(xs,a):
        for x in reversed(xs): a=all_(x,a)
        return a
    x,y,zv,u=map(v,range(4))
    equality=(
        close([0],eq(x,x)),
        close([0,1],imp(eq(x,y),eq(y,x))),
        close([0,1,2],imp(eq(x,y),imp(eq(y,zv),eq(x,zv)))),
        close([0,1],imp(eq(x,y),eq(su(x),su(y)))),
        close([0,1,2,3],imp(eq(x,zv),imp(eq(y,u),eq(add(x,y),add(zv,u))))),
        close([0,1,2,3],imp(eq(x,zv),imp(eq(y,u),eq(mul(x,y),mul(zv,u))))),
    )
    arithmetic=(
        close([0],neg(eq(su(x),z))),
        close([0,1],imp(eq(su(x),su(y)),eq(x,y))),
        close([0],eq(add(x,z),x)),
        close([0,1],eq(add(x,su(y)),su(add(x,y)))),
        close([0],eq(mul(x,z),z)),
        close([0,1],eq(mul(x,su(y)),add(mul(x,y),x))),
        close([0],imp(neg(eq(x,z)),ex(1,eq(su(y),x)))),
    )
    return f,equality,arithmetic

def valid_row(ar,rule,a,ann,previous,f,equality,arithmetic):
    if rule>10: return False
    node=ar.nodes[a]
    I=lambda x,y:(IMP,x,y)
    patterns=(
        I("A",I("B","A")),
        I(I("A",I("B","C")),I(I("A","B"),I("A","C"))),
        I(I(I("A","B"),"A"),"A"),
        I((FALSE,),"A"),
    )
    if rule<4: return not ann and ar.pattern(patterns[rule],a)
    if rule==4:
        if not ann or ann[0]!=len(ann)-1: return False
        t=parse(ar,ann,1,len(ann),"t")
        if node[0]!=IMP: return False
        left=ar.nodes[node[1]]
        return left[0]==ALL and ar.substitute_matches(left[2],left[1],t,node[2])
    if rule==5:
        if ann or node[0]!=IMP: return False
        left=ar.nodes[node[1]]; right=ar.nodes[node[2]]
        if left[0]!=ALL or right[0]!=IMP: return False
        body=ar.nodes[left[2]]
        if body[0]!=IMP: return False
        return ar.nodes[right[1]]==(ALL,left[1],body[1]) and ar.nodes[right[2]]==(ALL,left[1],body[2])
    if rule==6:
        if ann or node[0]!=IMP: return False
        tail=ar.nodes[node[2]]
        return tail[0]==ALL and tail[2]==node[1] and not ar.free_in(node[1],tail[1])
    if rule in (7,8):
        bank=equality if rule==7 else arithmetic
        return len(ann)==1 and ann[0]<len(bank) and a==bank[ann[0]]
    if rule==9:
        if len(ann)!=2 or any(i>=len(previous) for i in ann): return False
        return ar.nodes[previous[ann[0]]]==(IMP,previous[ann[1]],a)
    if len(ann)!=2 or ann[0]>=len(previous): return False
    return node==(ALL,ann[1],previous[ann[0]])

def verify_fields(xs,require_refutation=True):
    """Total Boolean on finite field lists; uncapped mathematical syntax."""
    if any(type(x) is not int or x<0 for x in xs): return False
    try:
        ar=Arena(); f,equality,arithmetic=fixed_axioms(ar)
        at=0;end=len(xs)
        def get(stop):
            nonlocal at
            if at>=stop: raise BadProof("truncated fields")
            x=xs[at];at+=1;return x
        def block(stop):
            nonlocal at
            n=get(stop)
            if n>stop-at: raise BadProof("block length")
            start=at;at+=n;return start,at
        n=get(end)
        if n<1 or n>end-at: return False
        previous=[]
        for _ in range(n):
            rs,re=block(end);outer=at;at=rs
            rule=get(re)
            fs,fe=block(re);a=parse(ar,xs,fs,fe,"f")
            ns,ne=block(re);ann=xs[ns:ne]
            if at!=re: return False
            at=outer
            if not valid_row(ar,rule,a,ann,previous,f,equality,arithmetic): return False
            previous.append(a)
        return at==end and (not require_refutation or previous[-1]==f)
    except BadProof:
        return False

def decode_code(p):
    """Independent arithmetic gamma decoder; malformed codes raise BadProof."""
    if type(p) is not int or p<=0: raise BadProof("not a positive integer")
    pos=p.bit_length()-2
    def take():
        nonlocal pos
        z=0
        while pos>=0 and ((p>>pos)&1)==0: z+=1;pos-=1
        if pos<z: raise BadProof("truncated gamma")
        value=(p>>(pos-z))&((1<<(z+1))-1)
        pos-=z+1
        return value
    count=take()-1
    if count>pos+1: raise BadProof("field count")
    fields=[]
    for _ in range(count): fields.append(take()-1)
    if pos!=-1: raise BadProof("trailing gamma")
    return fields

def verify_code(p,require_refutation=True):
    try: fields=decode_code(p)
    except BadProof: return False
    return verify_fields(fields,require_refutation=require_refutation)
