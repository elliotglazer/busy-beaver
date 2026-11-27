"""Reconstruct and validate all equational seed rows and their exact typed endpoints."""
from pathlib import Path
from copy import deepcopy
import hashlib,json
import equation_checker as eq
here=Path(__file__).resolve().parent
def cert(obj):
    dag=[]
    for j,entry in enumerate(obj['nodes']):
        tag,*vals=entry
        if tag=='T':assert all(type(i)is int and 0<=i<j for i in vals);v=tuple(dag[i]for i in vals)
        elif tag=='N':assert len(vals)==1 and type(vals[0])is int and vals[0]>=0;v=vals[0]
        else:assert tag=='S' and len(vals)==1 and type(vals[0])is str;v=vals[0]
        dag.append(v)
    zero=lambda k:('zero',k)
    succ=('succ',);pi=lambda n,i:('proj',n,i)
    comp=lambda n,f,*gs:('comp',n,f,tuple(gs));rec=lambda g,h:('rec',g,h)
    app=eq.app;V=eq.variable;z=app(zero(0));one=app(succ,z)
    onefn=comp(0,succ,zero(0));N=rec(onefn,zero(2));pred=rec(zero(0),pi(2,0))
    add=rec(pi(1,0),comp(3,succ,pi(3,1)));sub=rec(pi(1,0),comp(3,pred,pi(3,1)))
    mul=rec(zero(1),comp(3,add,pi(3,1),pi(3,2)))
    ab=comp(2,add,comp(2,sub,pi(2,0),pi(2,1)),comp(2,sub,pi(2,1),pi(2,0)))
    E=comp(2,N,ab);x,y=V(0),V(1);exy=app(E,x,y)
    expected={'diagonal':(1,app(E,x,x),one),'successor-subtraction':(2,app(sub,app(succ,x),app(succ,y)),app(sub,x,y)),
              'right-zero':(1,app(E,x,z),app(N,x)),'equality-mask':(2,app(mul,exy,x),app(mul,exy,y))}
    assert set(obj['seeds'])==set(expected)
    for k,d in obj['seeds'].items():
        rows=[dag[i]for i in d['rows']];ends=eq.check(rows)
        assert 0<=d['end']<len(ends)
        assert ends[d['end']]==expected[k]==dag[d['endpoint']]
    return sum(len(d['rows'])for d in obj['seeds'].values())
def main():
    o=json.loads((here/'equation-seeds.json').read_bytes());count=cert(o)
    changed=deepcopy(o);changed['seeds']['equality-mask']['end']=0
    try:cert(changed)
    except AssertionError:bad=True
    else:raise AssertionError('wrong mask endpoint accepted')
    d={'checked_rows':count,'bad_mask_endpoint_rejected':bad,'sha256':hashlib.sha256((here/'equation-seeds.json').read_bytes()).hexdigest()}
    (here/'equation-seeds-check.json').write_bytes((json.dumps(d,indent=2)+'\n').encode())
    print(d)
if __name__=='__main__':main()
