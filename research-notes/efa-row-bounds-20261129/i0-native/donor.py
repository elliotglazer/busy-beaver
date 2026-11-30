"""Extract Chang's finite native operation tree from its checked packed graph."""
import functools, re, subprocess, sys, os
from pathlib import Path
from collections import Counter
HERE=Path(__file__).resolve().parent
PIN='88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc'
CLONE=Path(os.environ.get('CHANG_REPO',str(HERE.parents[3]/'chang-large-cardinal-review')))
def blob(path):
    return subprocess.check_output(['git','-c','safe.directory='+CLONE.as_posix(),'-C',str(CLONE),'show',f'{PIN}:I0-451/{path}'])
table_src=blob('ProofSources/I0451/Tables.lean').decode()
def packed(name):return int(re.search(r'def '+name+r' : Table := (0x[0-9a-f]+)',table_src)[1],16)
graph=packed('decoderGraph')
def arm(q,p,e,b):
    n=graph>>(11*(8*q+4*e+2*p+b))&2047
    assert n
    return (n-1,b,p) if n<=451 else n
# Canonical structured native register instruction tree. Negative ids are node
# handles, positive ids are exact terminal opcodes in FastGraph.lean.
nodes={}; edges={}
def seq(a,b):
    if (a,b) not in nodes:
        k=-len(nodes)-1;nodes[a,b]=k;edges[k]=(a,b)
    return nodes[a,b]
@functools.cache
def tree(x):
    if isinstance(x,int):return x
    return seq(tree(arm(*x,0)),tree(arm(*x,1)))
OP={'push':(108,0,0),'one':(104,0,0),'two':(117,1,0),'saveOne':(91,0,0),'saveTwo':(84,1,0),'imp':(105,1,0),'value':(279,1,1),'queue':(29,0,0),'clr4':(139,0,0),'clr5':(134,1,0),'clr3':(373,1,1),'move6to3':(19,1,1),'move7to8':(30,1,0),'move7to6':(99,0,1),'move6to5':(102,1,0),'move6to1':(162,0,1),'move4to5':(450,0,1),'copy3to6and1':(190,0,1),'copy3to6and7':(446,0,0),'clearMatch':(447,1,0)}
inv={tree(c):op for op,c in OP.items()}
def decode(t,path=''):
    if t in inv:yield path,inv[t]
    elif 452<=t<461:yield path,'i'+str(t-452)
    else:
        assert t<0,(t,path)
        for i,a in enumerate(edges[t]):yield from decode(a,path+str(i))
@functools.cache
def flatten(t):return tuple(op for _,op in decode(t))
if __name__=='__main__':
    extra=tree((155,1,0));ops=list(decode(extra));print(len(ops),Counter(o for _,o in ops))
    print(ops[:20],ops[-26:])

