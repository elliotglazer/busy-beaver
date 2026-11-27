"""Bounded truth-table candidates for the unchanged full-FO ADJ matrix."""
import json
I=lambda a,b:('I',a,b)
F,X,Y,Z='F','X','Y','Z'
N=lambda a:I(a,F)
And=lambda a,b:N(I(a,N(b)))
Or=lambda a,b:I(N(a),b)
standard=And(I(X,Or(Y,Z)),I(Or(Y,Z),X))
eight=I(I(I(X,Y),I(I(Y,X),Z)),I(I(X,I(Z,F)),F))
factored=And(I(Or(Y,Z),X),I(N(Y),I(X,Z)))
def evaluate(f,e):
    return e[f] if isinstance(f,str) else (not evaluate(f[1],e)) or evaluate(f[2],e)
def census(f):
    if isinstance(f,str):return {f:1,'I':0}
    a,b=census(f[1]),census(f[2]);return {k:a.get(k,0)+b.get(k,0)+(k=='I') for k in set(a)|set(b)|{'I'}}
def table(f):
    return [int(evaluate(f,{'F':False,'X':bool(k&1),'Y':bool(k&2),'Z':bool(k&4)})) for k in range(8)]
def minimal_I():
    # Four literal truth functions. All formula trees use just I and these leaves.
    d={0:0,170:0,204:0,240:0}
    changed=True
    while changed:
        changed=False
        old=list(d.items())
        for u,cu in old:
            for v,cv in old:
                w=(~u|v)&255;c=cu+cv+1
                if w not in d or c<d[w]:d[w]=c;changed=True
    return d[169],len(d)
if __name__=='__main__':
    out={n:{'ast':f,'counts':census(f),'truth_table':table(f)} for n,f in [('standard',standard),('eight',eight),('factored',factored)]}
    assert all(v['truth_table']==[1,0,0,1,0,1,0,1] for v in out.values())
    m,count=minimal_I();assert(m,count)==(8,256)
    out['minimal_implication_count']=m
    out['truth_functions_reached']=count
    out['scope']='Truth tables and formula-tree I count only; no source/DAG/state price.'
    print(json.dumps(out,indent=2))
