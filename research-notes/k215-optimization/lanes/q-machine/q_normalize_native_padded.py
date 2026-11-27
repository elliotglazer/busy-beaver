"""Three bounded exact-CFG normalizations of arithmetic/stack fragments."""
from pathlib import Path
from functools import cache
from collections import defaultdict
import sys,json,hashlib
P=Path(__file__).parent
sys.path[:0]=[str(P.parent/'formula-encoding/pa196-backend'),str(P.parent/'q-machine'),str(P.parent/'pra-machine')]
import baseline as pa,c0_driver as d,pra_emitter as pe
s=pa.s;old=s.tree(json.loads((P/'q-pa-native-vars.sites.json').read_text()));original_cfg=s.graph_intervals(s.sites(old))
@cache
def nleaf(t):return 1 if s.leaf(t)else nleaf(t[0])+nleaf(t[1])
@cache
def key(t):return tuple((tuple(e),tuple(js))for e,js in s.graph_intervals(s.sites(t)))
oldnodes=set()
def visit(t):
    if s.leaf(t)or t in oldnodes:return
    oldnodes.add(t);visit(t[0]);visit(t[1])
visit(old)
native=defaultdict(list)
for name,t in pa.N.items():
    if 2<=nleaf(t)<=150 and s.boundary(t)==(0,0,False):native[key(t)].append((t,name))
repls={}
for t in oldnodes:
    if not 2<=nleaf(t)<=150 or s.boundary(t)!=(0,0,False):continue
    if any(t==x for x,n in native[key(t)]):continue
    opts=[(x,n)for x,n in native[key(t)]if x!=t]
    if opts:repls[t]=min(opts,key=lambda x:s.metrics(x[0])['dag_nodes'])
assert key(pe.pair2)==key(d.mac['I']) and s.boundary(pe.pair2)==s.boundary(d.mac['I'])==(0,0,False)
variant='padded';changes=[];wrapped=[];noop=(('CB',1),('CB',1))
# The second control is unreachable; safety is checked by the full CFG below.
def safe(t,p):return not any(op=='CD'and arg in(2,8)and(p+path).endswith('000000')for path,op,arg in s.sites(t))
def go(t,p='',i=0):
    v=None;name=None
    if t==d.mac['I']:v=pe.pair2;name='pair2'
    elif t in repls:v,name=repls[t]
    if v is not None:
        pad=not safe(v,p)
        if pad:
            assert safe(v,p+'1'),('padding insufficient',p,name)
            v=(noop,v);wrapped.append(i)
        changes.append({'path':p,'old_leaf':i,'kind':name,'leaves':nleaf(t),'identity_prefix':pad})
        return v
    return t if s.leaf(t)else(go(t[0],p+'0',i),go(t[1],p+'1',i+nleaf(t[0])))
new=go(old);rows=s.sites(new);G=s.graph_intervals(rows);assert G==s.graph_arithmetic(rows)[0]
import bisect
wrapped.sort();mapping={i:i+2*bisect.bisect_right(wrapped,i)for i in range(len(original_cfg))}
reverse={v:k for k,v in mapping.items()};skip={i+2*j+k for j,i in enumerate(wrapped)for k in(0,1)}
def collapse(i):
    visited=set()
    while i in skip:
        assert i not in visited;visited.add(i)
        assert G[i][0]==['identity'] and len(G[i][1])==1
        i=G[i][1][0]
    return reverse[i]
assert collapse(0)==0
for i,(effect,targets)in enumerate(original_cfg):
    eff2,targets2=G[mapping[i]]
    assert effect==eff2 and targets==[collapse(j)for j in targets2],i
raw=s.compact(rows);(P/'q-pa-padded-native.sites.json').write_bytes(raw)
report={'status':'EXACT_STUTTERING_FULL_CFG_EQUIVALENCE','variant':variant,'replacements':changes,'inserted_identity_blocks':len(wrapped),'wrapped_old_leaf_starts':wrapped,'metrics':s.metrics(new),'source_sha256':hashlib.sha256(raw).hexdigest(),'old_source_sha256':hashlib.sha256(s.compact(s.sites(old))).hexdigest(),'proof':'All old effects and successors agree after skipping only inserted unconditional identity controls. Each padding block is (CB1,CB1), with its second leaf unreachable.'}
(P/'q-pa-padded-native.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k!='replacements'},indent=2))

