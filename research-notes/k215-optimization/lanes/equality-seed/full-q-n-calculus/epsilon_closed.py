"""Closed-term epsilon codec; no machine free-variable constructor.
The external full proof is closed by substituting zero for all free variables.
"""
from pathlib import Path
import random,json
from epsilon_codec import P,unpair,I,E,B,valuation,rand_ast,ast_open

def EPS(a):return 4*a+1
def Bound(k):return 4*k+3

def decode(n,m):
    if m=='f':
        if n==0:return('T',)
        if n==1:return('F',)
        a,b=unpair(n//2 if n%2==0 else(n-3)//2)
        mm='f'if n%2==0 else't'
        return('I'if mm=='f'else'E',decode(a,mm),decode(b,mm))
    if n==0:return('Z',)
    if n%2==0:
        a,b=unpair((n-2)//2);return('B',decode(a,'t'),decode(b,'t'))
    if n%4==1:return('EPS',decode((n-1)//4,'f'))
    return('BOUND',(n-3)//4)

def encode(a):
    k=a[0]
    if k in('T','Z','V'):return 0 # globally close all external free variables
    if k=='F':return 1
    if k=='EPS':return EPS(encode(a[1]))
    if k=='BOUND':return Bound(a[1])
    return {'I':I,'E':E,'B':B}[k](encode(a[1]),encode(a[2]))

def scoped(n,m,d):
    a=decode(n,m)
    def walk(a,d):
        k=a[0]
        if k=='BOUND':return a[1]<d
        if k=='EPS':return walk(a[1],d+1)
        if k in('I','E','B'):return walk(a[1],d)and walk(a[2],d)
        return True
    return walk(a,d)

class Escape(ValueError):pass

def open_stack(n,t,mode='f'):
    """Single explicit continuation stack; every scope comparison is retained."""
    todo=[('visit',n,mode,0)];values=[];operations=0;maximum=1
    while todo:
        operations+=1;op,*r=todo.pop()
        if op=='build':
            k=r[0]
            if k=='EPS':values.append(EPS(values.pop()))
            else:
                b=values.pop();a=values.pop();values.append({'I':I,'E':E,'B':B}[k](a,b))
            continue
        n,m,d=r
        if m=='f':
            if n in(0,1):values.append(n);continue
            a,b=unpair(n//2 if n%2==0 else(n-3)//2)
            mm='f'if n%2==0 else't';k='I'if mm=='f'else'E'
            todo.extend([('build',k),('visit',b,mm,d),('visit',a,mm,d)])
        elif n==0:values.append(0)
        elif n%2==0:
            a,b=unpair((n-2)//2)
            todo.extend([('build','B'),('visit',b,'t',d),('visit',a,'t',d)])
        elif n%4==1:
            todo.extend([('build','EPS'),('visit',(n-1)//4,'f',d+1)])
        else:
            k=(n-3)//4
            if k<d:values.append(n)
            elif k==d:values.append(t)
            else:raise Escape((k,d))
        maximum=max(maximum,len(todo))
    assert len(values)==1
    return values[0],operations,maximum

def critical(a,t):
    if not scoped(t,'t',0):return 0
    try:return I(open_stack(a,t)[0],open_stack(a,EPS(a))[0])
    except Escape:return 0

def critical_clean(a,t):
    """Same complete family with an automatic witness-closing first pass.
    Open(t,0) either rejects an index above its one ambient binder or returns
    a locally closed term. Every originally closed witness is left fixed.
    This permits the exact same opening routine for all three traversals.
    """
    try:
        tt=open_stack(t,0,'t')[0]
        assert scoped(tt,'t',0)
        return I(open_stack(a,tt)[0],open_stack(a,EPS(a))[0])
    except Escape:return 0

def rows(a,b,c):
    F=1;l=E(B(B(a,b),c),B(a,b));aa=E(B(a,c),a);rr=E(c,b)
    return [I(E(B(0,a),0),F),I(l,I(I(aa,F),rr)),I(aa,l),
      E(B(B(a,b),b),B(a,b)),I(E(c,a),I(E(c,b),E(a,b))),
      I(E(a,b),E(B(a,c),B(b,c))),I(E(a,b),E(B(c,a),B(c,b))),critical(a,b)]

def main():
    r=random.Random(3195);counts={};maxops=maxstack=0
    for mode in('t','f'):
        for n in range(2048):assert encode(decode(n,mode))==n
    counts['raw_codec_roundtrips']=4096
    for _ in range(2500):
        a=encode(rand_ast(r,'f',5,1));t=encode(rand_ast(r,'t',4,0))
        assert scoped(a,'f',1)and scoped(t,'t',0)
        v,ops,stack=open_stack(a,t)
        assert v==encode(ast_open(decode(a,'f'),decode(t,'t')))
        assert critical(a,t)==critical_clean(a,t)
        model=(3,[[r.randrange(3)for _ in range(3)]for _ in range(3)],
          [[bool(r.randrange(2))for _ in range(3)]for _ in range(3)],[0,0,0])
        assert valuation(decode(critical(a,t),'f'),model)
        assert valuation(decode(v,'f'),model)==valuation(decode(a,'f'),model,(valuation(decode(t,'t'),model),))
        maxops=max(maxops,ops);maxstack=max(maxstack,stack)
    counts['closed_critical_and_stack_cases']=2500
    for a in range(128):
        for t in range(128):
            z=critical_clean(a,t)
            assert z==0 or(scoped(z,'f',0)and scoped(a,'f',1))
    counts['auto_closed_witness_scope_cases']=16384
    assert critical(E(Bound(1),0),0)==0
    assert critical(E(Bound(0),0),Bound(0))==0
    assert critical_clean(E(Bound(0),0),Bound(0))==critical(E(Bound(0),0),0)
    report={'status':'CLOSED_EPSILON_STACK_PROTOTYPE_PASS','counts':counts,
       'maximum_tested_abstract_stack_operations':maxops,'maximum_tested_continuation_depth':maxstack,
       'scope':'Exact eight-family functional emitter and scoped iterative opening; not M6 source or literal states.'}
    Path(__file__).with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report))
if __name__=='__main__':main()
