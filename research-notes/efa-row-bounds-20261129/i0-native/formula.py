"""Native formula-stack replay and source intervals in the Berkeley output."""
from donor import *
import math
class Item:
    def __init__(self,term,start,end):self.term,self.start,self.end=term,start,end
def tag(t):
    if isinstance(t,int):
        if not t:return ('true',)
        w=t//4;j=(math.isqrt(8*w+1)-1)//2;b=w-j*(j+1)//2
        return (t%4,j-b,b)
    return t
def leaf_pair(a,b):
    if isinstance(a,int) and isinstance(b,int) and max(a,b)<20:return 2*(a+b)*(a+b+1)+4*b
    return (0,a,b)
def add(t,n):
    if isinstance(t,int):return t+n
    assert t[0]+n<4
    return (t[0]+n,*t[1:])
def replay(ops):
    orig=object();top=Item(orig,-1,-1);stack=[];params=[0,0,0];hist=[]
    for n,op in enumerate(ops):
        if op in ('one','push','value'):
            stack.append(top)
            value=0 if op=='push' else 1
            if op=='value':
                value=('val',params[1],params[2],params[0]);params=[0,0,0]
            top=Item(value,n,n)
        elif op=='imp':
            a=stack.pop();top=Item(leaf_pair(a.term,top.term),a.start,n)
        elif op in ('i1','two'):top=Item(add(top.term,1 if op=='i1' else 2),top.start,n)
        elif op in ('i3','i4','i5'):params[int(op[1])-3]+=1
        elif op in ('clr4','clr5'):params[int(op[-1])-3]=0
        else:raise ValueError(op)
        hist.append(top)
    assert not any(params)
    return stack,top,hist
def fdisplay(x,depth=5):
    z=tag(x)
    if len(z)==1:return 'T'
    k,*args=z
    if k=='val':return 'v'+str(args)
    a,b=args
    if k==1:return f'm{a}.{b}'
    if k==3:return f'={a}.{b}'
    if depth==0:return '…'
    if k==2:return f'A{a}('+fdisplay(b,depth-1)+')'
    return '('+fdisplay(a,depth-1)+'>'+fdisplay(b,depth-1)+')'
def analyze():
    ops=flatten(tree((155,1,0)))
    st,out,hist=replay(ops)
    print('stack',[(q.start,q.end) for q in st],'top',out.start,out.end)
    def show(t,level):
        vs=[(i.start,i.end) for i in hist if i.term==t and isinstance(i.term,tuple)]
        if vs:print(' '*level,fdisplay(t,2),vs[-1])
        if level<11:
            k,*args=tag(t)
            if k==0:
                for v in args:show(v,level+1)
            if k==2:show(args[1],level+1)
    show(out.term,0)
    print('macro arguments',[s.term for i,s in enumerate(hist) if ops[i]=='value'])
if __name__=='__main__':analyze()

