"""Compile the finite PRA judgements to a deterministic binary-stack program."""
from rules import *

class Program:
    def __init__(self):
        self.nodes=[]
        self.links={}
        self.counter=0
    def label(self):
        self.counter+=1
        return -self.counter
    def bind(self,lab,pc):
        assert lab not in self.links
        self.links[lab]=pc
        return lab
    def node(self,*args):
        self.nodes.append(args)
        return len(self.nodes)-1
    def push(self,s,b,n): return self.node('push',s,b,n)
    def pop(self,s,empty,z,o): return self.node('pop',s,empty,z,o)
    def resolve(self,n):
        while n<0: n=self.links[n]
        return n

def make():
    vcount=max(len(variables(h,*ps)) for _,h,ps in rules)
    C,W,T,G,E,R,B=range(7)
    V=[7+i for i in range(vcount)]
    num=7+vcount
    p=Program()
    step=p.label()
    reset=p.label()
    halt=p.node('halt')

    def transfer(src,targets,n):
        loop=p.label()
        def add(b):
            pc=loop
            for dst in targets: pc=p.push(dst,b,pc)
            return pc
        return p.bind(loop,p.pop(src,n,add(0),add(1)))
    def clear(src,n):
        loop=p.label()
        return p.bind(loop,p.pop(src,n,loop,loop))
    def copy(src,dst,n):
        return transfer(src,[R],transfer(R,[src,dst],n))
    def take(dst,n):
        done=transfer(R,[dst],n)
        loop=p.label()
        after_zero=p.pop(B,done,loop,loop)
        return p.bind(loop,p.pop(T,reset,p.push(R,0,after_zero),p.push(R,1,p.push(B,1,loop))))
    def compare(n):
        k=p.label()
        z=p.pop(G,reset,k,reset)
        o=p.pop(G,reset,reset,k)
        return p.bind(k,p.pop(E,n,z,o))
    def emit(tree,dst,vs,n):
        if isinstance(tree,str): return copy(V[vs.index(tree)],dst,n)
        if isinstance(tree,Pair):
            return emit(tree.r,dst,vs,emit(tree.l,dst,vs,p.push(dst,1,n)))
        assert tree==O
        return p.push(dst,0,n)
    def clause(h,ps):
        vs=variables(h,*ps)
        k=step
        for i in range(len(vs)): k=clear(V[i],k)
        k=emit(h,G,vs,k)
        for pre in reversed(ps): k=emit(pre,E,vs,compare(k))
        for i in reversed(range(len(vs))): k=take(V[i],k)
        return k
    cmds=[p.push(T,0,step),p.push(T,1,step),emit(D(false),E,[],compare(halt))]
    cmds += [clause(h,ps) for _,h,ps in rules]
    # Unary operation k has low-to-high bits 1^k 0.
    q=reset
    for pc in reversed(cmds): q=p.pop(W,reset,pc,q)
    p.bind(step,q)
    # Binary increment on C, then make a non-destructive working copy.
    copied=copy(C,W,step)
    commit=p.push(C,1,transfer(R,[C],copied))
    carry=p.label()
    p.bind(carry,p.pop(C,commit,commit,p.push(R,0,carry)))
    q=carry
    for stack in range(1,num): q=clear(stack,q)
    p.bind(reset,q)
    nodes=[]
    for op,*args in p.nodes:
        if op=='push': nodes.append((op,*args[:2],p.resolve(args[2])))
        elif op=='pop': nodes.append((op,args[0],*[p.resolve(v) for v in args[1:]]))
        else: nodes.append((op,))
    return num,nodes,p.resolve(reset),p.resolve(step),[p.resolve(pc) for pc in cmds]
