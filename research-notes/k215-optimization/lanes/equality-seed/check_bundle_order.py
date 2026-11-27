"""K/S-only stored proof of exchanging the two bundled antecedents."""
from pathlib import Path
import importlib.util,json,hashlib
HERE=Path(__file__).resolve().parent
s=importlib.util.spec_from_file_location('builder',HERE.parent/'logical-basis/upstream_check_derivation.py')
u=importlib.util.module_from_spec(s);s.loader.exec_module(u)
I,N=u.I,u.N
v,d,k=map(u.P,['Vrel','Delta','Nks'])
source=N(I(v,I(d,k)));target=N(I(d,I(v,k)))
h=u.hyp(source);sw=u.hyp(I(d,I(v,k)));hv=u.hyp(v);hd=u.hyp(d)
original=u.ded(hv,u.ded(hd,u.mp(u.mp(sw,hd),hv)))
proof=u.ded(h,u.ded(sw,u.mp(h,original)))
assert u.form(proof)==I(source,target) and not u.nodes[proof]['open']
needed=set()
def visit(i):
    if i in needed:return
    for p in u.nodes[i]['parents']:visit(p)
    needed.add(i)
visit(proof)
order=sorted(needed);ids={old:new for new,old in enumerate(order)}
terms=[];ti={}
def term(f):
    if f in ti:return ti[f]
    row=list(f) if f[0] in ['zero','parameter'] else [f[0]]+[term(x) for x in f[1:]]
    n=len(terms);terms.append(row);ti[f]=n;return n
nodes=[]
for i in order:
    n=u.nodes[i];assert not n['open'] and n['rule'] in ['K','S','mp']
    nodes.append([n['rule'],term(n['formula']),[ids[p] for p in n['parents']],[term(a) for a in n['args']]])
record={'terms':terms,'nodes':nodes,'output':ids[proof],'goal':term(I(source,target))}

def check(r,goal):
    fs=[]
    for row in r['terms']:
        fs.append(tuple(row) if row[0] in ['zero','parameter'] else (row[0],*[fs[x] for x in row[1:]]))
    checked=[]
    for i,(rule,f,ps,args) in enumerate(r['nodes']):
        f=fs[f];a=[fs[x] for x in args]
        if rule=='K':
            x,y=a;assert not ps and f==('I',x,('I',y,x))
        elif rule=='S':
            x,y,z=a;assert not ps and f==('I',('I',x,('I',y,z)),('I',('I',x,y),('I',x,z)))
        else:
            assert rule=='mp' and len(ps)==2 and not a and all(0<=p<i for p in ps)
            assert checked[ps[0]]==('I',checked[ps[1]],f)
        checked.append(f)
    assert checked[r['output']]==goal==fs[r['goal']]
raw=(json.dumps(record,separators=(',',':'))+'\n').encode()
check(json.loads(raw),I(source,target))
try:check(json.loads(raw),I(source,N(target)))
except AssertionError:pass
else:raise AssertionError('negative control accepted')
(HERE/'bundle-order-certificate.json').write_bytes(raw)
result={'status':'pass','nodes':len(nodes),'terms':len(terms),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'resources':['K','S','MP'],'statement':'N(I(Vrel,I(Delta,Nks))) -> N(I(Delta,I(Vrel,Nks)))','negative_control':'altered conclusion rejected','scope':'Explicit Hilbert derivation for arbitrary native formula-code parameters; no modal or seed axiom used.'}
(HERE/'bundle-order-result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
