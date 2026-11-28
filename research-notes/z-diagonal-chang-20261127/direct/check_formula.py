"""Compare the actual numerical gate to independent, alpha-normalized first-order axioms."""
import json
from pathlib import Path
from collections import Counter

def im(p,q):return ('im',p,q)
def al(x,p):return ('all',x,p)
def ne(p):return im(p,'F')
def either(p,q):return im(ne(p),q)
def both(p,q):return ne(im(p,ne(q)))
def iff(p,q):return both(im(p,q),im(q,p))
def ex(x,p):return ne(al(x,ne(p)))
def mem(x,y):return ('mem',x,y)
def subset(x,y):return al('element',im(mem('element',x),mem('element',y)))
def co(x,y):return al('compare',iff(mem('compare',x),mem('compare',y)))
def succ(x,y):return al('point',iff(mem('point',y),either(mem('point',x),co('point',x))))
def ind(w):
    e=ex('empty',both(mem('empty',w),al('point',ne(mem('point','empty')))))
    s=al('parent',im(mem('parent',w),ex('successor',both(mem('successor',w),succ('parent','successor')))))
    return both(e,s)
def spec(mode):
    ext=al('l',al('r',im(co('l','r'),al('t',iff(mem('l','t'),mem('r','t'))))))
    wf=ne(ex('alias',both(co('alias','w'),mem('alias','w'))))
    trans=al('u',im(mem('u','w'),subset('u','w')))
    seed=ex('w',both(wf,both(trans,ind('w'))))
    anchor=ex('out',al('x',iff(mem('x','out'),either(co('x','a'),both(subset('x','a'),('rel','x','a'))))))
    bare=ex('out',al('x',both(im(mem('x','out'),('rel','x','a')),im(subset('x','a'),im(('rel','x','a'),mem('x','out'))))))
    drop=al('l',al('r',ex('out',al('x',iff(mem('x','out'),both(mem('x','l'),ne(co('x','r'))))))))
    return {'diagonal-seed':[ext,seed,anchor],'diagonal-fallback':[ext,ex('w',ind('w')),drop,anchor],'power':[ext,ex('w',ind('w')),bare]}[mode]

def normalize(f,env):
    if f=='F':return 'F'
    op,*args=f
    if op=='all':
        v,p=args;return ('all',normalize(p,[v]+env))
    if op=='im':return ('im',*(normalize(p,env) for p in args))
    assert op in ('mem','rel') and args[0]!=args[1]
    return (op,*(env.index(v) for v in args))

def unneg(t):
    assert t[0]=='I' and t[2]==1
    return t[1]
def unand(t):
    body=unneg(t);assert body[0]=='I';return body[1],unneg(body[2])
def variable(v,binder):
    if isinstance(v,list):
        assert v==['+','A',4];return binder
    assert isinstance(v,int) and v>0
    return v
def decode(t,binder):
    if t==1:return 'F'
    if t=='A':return ('rel',1,3)
    op,l,r=t
    if op=='I':return im(decode(l,binder),decode(r,binder))
    if op=='Q':return al(variable(r,binder),decode(l,binder))
    assert op=='M',"nonlogical object equality must be eliminated"
    return mem(variable(l,binder),variable(r,binder))
def run(fname):
    packet=json.loads(Path(fname).read_text());t=packet['ast']
    outer=unneg(t);v1,inner=outer[1:];v2,negative=inner[1:]
    assert outer[0]==inner[0]=='I'
    assert v1==['I',['E','H','D'],['Q',['E','H','D'],'A']]
    assert v2==['I',['M','H','D'],['Q',['M','H','D'],'A']]
    mode=Path(fname).name.split('-program')[0];targets=spec(mode)
    symmetry,remaining=unand(unneg(negative));rows=[]
    assert symmetry==['I',['E','H','D'],['E','D','H']]
    for _ in targets[:-1]:
        first,remaining=unand(remaining);rows.append(first)
    rows.append(remaining)
    forbidden={0,2,5,9}
    for i,(raw,axiom) in enumerate(zip(rows,targets)):
        target=normalize(axiom,['a'] if i==len(targets)-1 else [])
        # Covers every collision of the output name with a fixed binder. For larger p every
        # input label inside p is at most p and the output label exceeds all fixed labels.
        for code in [*range(29),10**8]:
            actual=normalize(decode(raw,code+4),[3] if i==len(targets)-1 else [])
            assert actual==target,(mode,i,code)
        def ws(f):
            if f=='F':return
            op,*xs=f
            if op=='all':
                assert xs[0] not in forbidden;ws(xs[1])
            elif op=='im':
                for child in xs:ws(child)
            else:assert xs[0]!=xs[1] and all(x not in forbidden for x in xs)
        ws(decode(raw,10**8+4))
    return {'axioms':len(rows),'all_equal_after_alpha':True,'small_output_name_cases':29,'guarded_vacuity_axioms':2,'primitive_equality_symmetry':True,'distinct_membership_arguments':True}
if __name__=='__main__':
    import sys
    print(json.dumps(run(sys.argv[1])))
