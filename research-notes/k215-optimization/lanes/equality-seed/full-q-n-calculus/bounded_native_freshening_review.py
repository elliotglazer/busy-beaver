"""Independent freshening/generalized-identity checks; no author report writes."""
import ast,math,types,random,json,hashlib
from pathlib import Path
HERE=Path(__file__).resolve().parent
OTHER=HERE.parents[1]/'logical-basis/bb195-metatheory'
def functions(path,ns):
    t=ast.parse(path.read_text(encoding='utf-8'))
    exec(compile(ast.Module(body=[x for x in t.body if isinstance(x,ast.FunctionDef)],type_ignores=[]),str(path),'exec'),ns)
    return ns
f=functions(OTHER/'bounded-native-freshening.py',{'isqrt':math.isqrt,'F':('F',)})
g=functions(OTHER/'bounded-freshening-scan-check.py',{'f':types.SimpleNamespace(**f)})
def theta(p,h,gamma):
    def lab(v):
        if v>=h:return v
        for i in range(len(gamma)-1,-1,-1):
            if gamma[i]==v:return h+i
        return v
    k=p[0]
    if k=='F':return p
    if k=='I':return(k,theta(p[1],h,gamma),theta(p[2],h,gamma))
    if k=='Q':return(k,p[1],theta(p[2],h,gamma))
    return(k,lab(p[1]),lab(p[2]))
def make(r,depth):
    if depth==0 or r.randrange(4)==0:
        return('F',)if r.randrange(5)==0 else(r.choice(('R','E')),r.randrange(1,5),r.randrange(1,5))
    if r.randrange(2):return('Q',r.randrange(1,5),make(r,depth-1))
    return('I',make(r,depth-1),make(r,depth-1))
r=random.Random(219195);identities=traces=scans=bindings=nonempty=0
for _ in range(100):
    p=make(r,4);h=5
    gamma=tuple(r.randrange(1,5)for _ in range(r.randrange(6)))
    nonempty+=bool(gamma)
    left=f['lexical'](p,h,gamma)
    right=theta(f['fresh'](p,h+len(gamma)),h,gamma)
    assert left==right;identities+=1
    assert f['binding'](left,tuple(h+i for i in range(len(gamma))))==f['binding'](p,gamma);bindings+=1
    c=f['enc'](p);b,m,trace=f['run'](c,h)
    assert trace[-1][1]==f['enc'](f['fresh'](p,h));traces+=1
    for cfg in trace:
        if not cfg[0]:break
        n=cfg[0][-1][0];a,z=f['unpair'](n//4)if n>1 else(0,0)
        records,code=g['scan'](cfg,a,z,m)
        _,count,ja,jb=records[-1]
        assert count==sum(fr[1]==3 for fr in cfg[0])
        for v,j in((a,ja),(z,jb)):
            match=[i for i,fr in enumerate(cfg[0],1)if fr[1]==3 and f['unpair'](fr[0]//4)[1]==v]
            assert j==(max(match)if match else 0)
        assert code.bit_length()<=6*m*m
        if m<=10:assert f['pack'](cfg,m).bit_length()<=16*m**3
        scans+=1
out={'status':'INDEPENDENT_FRESHENING_REVIEW_PASS','generalized_identity_cases':identities,'context_binding_cases':bindings,'nonempty_contexts':nonempty,'complete_trace_cases':traces,'scan_witness_cases':scans,'scope':'Conventional audit and bounded diagnostics only; no kernel or logical alpha-equivalence theorem.'}
(HERE/'bounded-native-freshening-review.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
print(json.dumps(out))
