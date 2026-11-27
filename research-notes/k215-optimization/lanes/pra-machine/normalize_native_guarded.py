"""Three bounded exact-CFG normalizations of arithmetic/stack fragments."""
from pathlib import Path
from functools import cache
from collections import defaultdict
import sys,json,hashlib
P=Path(__file__).parent
sys.path[:0]=[str(P.parent/'formula-encoding/pa196-backend'),str(P.parent/'q-machine')]
import baseline as pa,c0_driver as d,pra_emitter as pe
s=pa.s;old=s.tree(json.loads((P/'pra-pa-native-vars.sites.json').read_text()));original_cfg=s.graph_intervals(s.sites(old))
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
results=[]
for variant in('guarded',):
    changes=[]
    def safe(t,p):
        return not any(op=='CD'and arg in(2,8)and(p+path).endswith('000000')for path,op,arg in s.sites(t))
    def go(t,p=''):
        if variant!='closed'and t==d.mac['I'] and safe(pe.pair2,p):
            changes.append({'path':p,'kind':'pair2','leaves':nleaf(t)});return pe.pair2
        if variant!='pair2'and t in repls and safe(repls[t][0],p):
            v,name=repls[t];changes.append({'path':p,'kind':name,'leaves':nleaf(t)});return v
        return t if s.leaf(t)else(go(t[0],p+'0'),go(t[1],p+'1'))
    new=go(old);rows=s.sites(new);G=s.graph_intervals(rows)
    assert G==original_cfg==s.graph_arithmetic(rows)[0]
    raw=s.compact(rows);out=P/('pra-pa-'+variant+'-native.sites.json');out.write_bytes(raw)
    report={'status':'EXACT_FULL_CFG_EQUALITY','variant':variant,'replacements':changes,'metrics':s.metrics(new),'source_sha256':hashlib.sha256(raw).hexdigest(),'old_source_sha256':hashlib.sha256(s.compact(s.sites(old))).hexdigest()}
    (P/('pra-pa-'+variant+'-native.json')).write_text(json.dumps(report,indent=2)+'\n')
    results.append({k:v for k,v in report.items()if k!='replacements'}|{'replacements':len(changes),'replacement_kinds':dict(__import__('collections').Counter(x['kind']for x in changes))})
print(json.dumps(results,indent=2))

