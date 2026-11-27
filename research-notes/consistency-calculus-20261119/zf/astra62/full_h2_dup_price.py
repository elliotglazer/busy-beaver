from pathlib import Path
import sys,itertools,json
from functools import cache
here=Path(__file__).resolve().parent
exec((here/'retime.py').read_text(encoding='utf-8-sig').split('facts=[]')[0])
sys.path.insert(0,str(here.parent.parent/'pa/astra62'))
from pa196_dup import e,test_macro
atoms=tuple(e.N['node'+str(k)] for k in (41,39,16,46,39,16))
@cache
def layouts(v):
    if len(v)==1:return [v[0]]
    return [(a,b) for k in range(1,len(v)) for a in layouts(v[:k]) for b in layouts(v[k:])]
records=[]; errors={}
for i,t in enumerate(layouts(atoms)):
    test_macro(t)
    for key,spans in [('eq',[(2340,2422)]),('mem',[(2584,2664)]),('both',[(2340,2422),(2584,2664)])]:
        new=sp.apply_closed_splices(tree,{span:t for span in spans})
        sites=sp.sites(new)
        assert sp.cfg_intervals(sites)==sp.cfg_arithmetic(sites)
        try:n,tab,live=price(new)
        except (KeyError,ValueError) as ex:
            errors[str(ex)]=errors.get(str(ex),0)+1;continue
        records.append((key,i,n,len(sites)))
print(len(records),errors,[(k,min((v for v in records if v[0]==k),key=lambda v:v[2],default=None)) for k in ('eq','mem','both')])
(here/'full-h2-dup-price.json').write_text(json.dumps(dict(records=records,errors=errors)))
entry=sym['run'](ops)[1]
sym2={}
part=code[code.index("Z=('zero',)"):code.index('result,trace=')]
exec(part.replace("if op=='push':","if op=='dup':stack.insert(0,t)\n  elif op=='push':"),sym2)
for l,r in [(2340,2422),(2584,2664)]:
    a=next(i for i,(x,y) in bind.items() if x==l)
    b=next(i+1 for i,(x,y) in bind.items() if y==r)
    assert sym2['run'](ops[:a]+['dup']+ops[b:])[0]==expected
from hashlib import sha256
key,i,n,length=min(records,key=lambda r:r[2])
new=sp.apply_closed_splices(tree,{(2584,2664):layouts(atoms)[i]})
n,tab,live=price(new)
stem='full-h2-dup-217'
ids={q:i for i,q in enumerate(sorted(live))};ids[209]=n
blob=''.join(f'{ids[q]} {b} {w} {"R" if d==1 else "L"} {ids[z]}\n' for (q,b),(w,d,z) in sorted(tab.items()) if q in live).encode()
src=s.compact(s.sites(new))
(here/(stem+'.tm')).write_bytes(blob)
(here/(stem+'.sites.json')).write_bytes(src)
(here/(stem+'-receipt.json')).write_text(json.dumps(dict(native_to_dense=ids,decoder_entry=ids[74],states=n,source_sha256=sha256(src).hexdigest(),sha256=sha256(blob).hexdigest())))
from native_physical import check
check(stem)
