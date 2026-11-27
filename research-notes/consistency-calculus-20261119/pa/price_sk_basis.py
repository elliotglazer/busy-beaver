"""Price every row of the complete SK-PA basis. Checker and driver excluded."""
from pathlib import Path
import sys,json,hashlib
from collections import Counter
import sk_pa_calculus as k
HERE=Path(__file__).resolve().parent
OLD=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes')
sys.path.insert(0,str(OLD/'formula-encoding'/'pa196-backend'))
import baseline as pa
def leaves(t):
    return [t] if isinstance(t,str) else leaves(t[1])+leaves(t[2])
def tokens(t):
    return [t] if isinstance(t,str) else tokens(t[1])+tokens(t[2])+['@']
def balance(xs):
    if len(xs)==1:return xs[0]
    n=len(xs)//2;return balance(xs[:n]),balance(xs[n:])
inc=('CI',1);four=((inc,inc),(inc,inc));two=(inc,inc)
hits=0
def shorten(t):
    global hits
    if t==four:hits+=1;return two
    return t if pa.s.leaf(t) else tuple(shorten(x) for x in t)
pair2=shorten(pa.mac['I']);assert hits==1
freq=Counter(x for t in k.BASIS.values() for x in leaves(t) if x not in ('a','b','c'))
codes={name:2*i+1 for i,(name,_) in enumerate(freq.most_common())}
mac={'@':pair2,**{v:pa.mac[v] for v in ('a','b','c')}}
for name,code in codes.items():mac[name]=pa.sp.serial([pa.mac['Z']]+[inc]*code)
trees=[];records=[]
for name,t in k.BASIS.items():
    ts=tokens(t);emitter=balance([mac[x] for x in ts]);trees.append(emitter)
    assert pa.s.boundary(emitter)==(0,0,False)
    records.append({'name':name,'tokens':len(ts),'applications':ts.count('@'),'metrics':pa.s.metrics(emitter)})
whole=balance(trees);rows=pa.s.sites(whole);raw=pa.s.compact(rows)
(HERE/'sk-pa-all-axioms.sites.json').write_bytes(raw)
out={'status':'ALL_14_AXIOM_ROWS_PRICED_NOT_A_MACHINE','constant_codes':codes,
     'whole_metrics':pa.s.metrics(whole),'whole_boundary':pa.s.boundary(whole),
     'rows':records,'source_sha256':hashlib.sha256(raw).hexdigest(),
     'mandatory_unpriced':['type inference / occurs check for each ground axiom instance',
         'all finite proof-command enumeration','typed contextual SK conversion command',
         'term-coded implication recognition and modus ponens','literal binary runtime and startup'],
     'no_physical_state_count':True}
(HERE/'sk-pa-all-axioms-price.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({key:value for key,value in out.items() if key!='rows'}))
if __name__=='__main__':pass
