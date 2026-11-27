"""Read-only check of the 21 no-G interfaces using sound addition bounds.
Does not replay primitive proof nodes or modify any reference artifact.
"""
from pathlib import Path
from functools import lru_cache
import gzip, hashlib, json
ROOT = Path(__file__).resolve().parents[2]
path = ROOT / 'lanes/integration/eind-interface-certificate.json'
raw = path.read_bytes()
assert hashlib.sha256(raw).hexdigest() == 'a229a947e66e75e4551827d16efc630ce164b08abb79c4dd1e7a0dbcb7ae47fa'
cert = json.loads(raw)
def expand(c):
    terms=[]
    for row in c['terms']:
        terms.append(tuple(row) if row[0] in ('zero','parameter') else (row[0],*[terms[i] for i in row[1:]]))
    return terms
ts=expand(cert); deps={}
for name, ref in cert['dependencies'].items():
    p=Path(ref['path']); data=p.read_bytes()
    assert hashlib.sha256(data).hexdigest()==ref['sha256']
    c=json.loads(gzip.decompress(data) if p.suffix=='.gz' else data)
    deps[name]=(c,expand(c))
@lru_cache(None)
def positive(t):
    return t[0] in ('R','Q','E','succ') or t[0] in ('I','add') and any(positive(a) for a in t[1:])
@lru_cache(None)
def bound(t,x):
    if t==x:return 0
    if t[0] not in ('R','Q','E','I','add','succ'):return -1
    result=-1
    for i,child in enumerate(t[1:]):
        q=bound(child,x)
        if q<0:continue
        strict=(t[0] in ('R','Q','E','succ')
            or t[0]=='I' and any(positive(a) for a in t[1:])
            or t[0]=='add' and any(positive(a) for j,a in enumerate(t[1:]) if i!=j))
        result=max(result,q,int(strict))
    return result
@lru_cache(None)
def substitute(t,mapping):
    env=dict(mapping)
    if t[0]=='parameter':return env[t[1]]
    if t[0]=='zero':return t
    return (t[0],*[substitute(a,mapping) for a in t[1:]])
links=[]
for row in cert['instances']:
    c,terms=deps[row['dependency']]
    env=tuple(sorted((k,ts[v]) for k,v in row['substitution'].items()))
    name=row['output']
    if row['dependency']=='special':
        guards=[(terms[x],terms[y]) for x,y in c['conditions'][name]]
    elif row['dependency']=='transport' and name.endswith('generic'):
        a,b,v=(('parameter',k) for k in ('a','b','v'))
        guards=[(a,b),(v,a),(v,b)]
    else:guards=[]
    links.append([(substitute(x,env),substitute(y,env)) for x,y in guards])
checks=0
for name,k in cert['outputs'].items():
    assumptions={(ts[x],ts[y]) for x,y in cert['conditions'][name]}
    seen=set();todo=[k]
    while todo:
        k=todo.pop()
        if k in seen:continue
        seen.add(k);rule,_,parents,args=cert['nodes'][k];todo.extend(parents)
        if rule=='SafeSeed':
            a,b,m=[ts[i] for i in args];guards=[(m,a),(m,b)]
        elif rule.startswith('lemma:'):guards=links[int(rule.split(':')[1])]
        else:guards=[]
        for x,y in guards:
            checks+=1
            assert ((x,y) in assumptions or (y,x) in assumptions or bound(x,y)==1 or bound(y,x)==1), (name,rule,x,y)
# The old overstrong addition inference is rejected.
x=('succ',('parameter','x')); z=('zero',)
assert bound(('add',x,z),x)==0
assert bound(('add',x,('succ',z)),x)==1
assert len(cert['outputs'])==21 and checks==288
print(json.dumps({'status':'PASS','endpoints':21,'reachable_guards':checks,'negative_control':'Positive x plus zero is not strictly larger than x.','scope':'Read-only guard audit; no primitive proof replay.'},indent=2))
