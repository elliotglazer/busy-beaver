"""Single baseline price of the root-proposed Boolean reset rewrite."""
from pathlib import Path
import sys,json,time,hashlib,datetime,itertools
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent.parent
sys.path[:0]=[str(L/'q-machine/full-first-order'),str(L/'formula-encoding/pa196-backend'),str(L/'physical-folds')]
import as_baseline as b
import as_schema as schema
import pa_word_dp as dp
from ci1_tail_guard import ci1_bad_sites
for x,y,z in itertools.product((False,True),repeat=3):
 imp=lambda a,c:not a or c
 assert ((not x)and(y or z))==imp(imp(y,x),not imp(z,x))
def rhs(a,c,v):
 x,y,z=b.R(a,c),b.R(a,v),b.E(v,c)
 return b.I(b.I(y,x),b.N(b.I(z,x)))
closed=b.Q('0',b.Q('1',b.Ex('2',b.Q('3',b.Iff(b.R('2','3'),rhs('0','1','3'))))))
u,v=b.R('a','b'),b.E('a','b')
open_formula=b.Ex(u,b.Q(v,b.Iff(b.R(u,v),rhs('a','b',v))))
results=[]
for name,f in [('closed',closed),('schema-HD',open_formula)]:
 raw,tokens=(b.make(f)[:2]if name=='closed'else schema.make(f))
 ro=b.s.sites(raw);dp.e.mac=b.mac;started=time.monotonic();new=dp.optimize(raw,2258,len(ro)-154,tokens,width=1,zero_bound=6)
 rr=b.s.sites(new);assert [r[1:]for r in rr]==[r[1:]for r in ro]
 assert b.s.graph_intervals(rr)==b.s.graph_arithmetic(rr)[0]==b.s.graph_intervals(ro)
 assert rr[:2258]==ro[:2258]and rr[-154:]==ro[-154:]
 data=b.s.compact(rr);p=H/f'as-boolean-{name}-dp.sites.json';p.write_bytes(data)
 rec={'variant':name,'formula':f,'tokens':tokens,'source':str(p),'source_sha256':hashlib.sha256(data).hexdigest(),'metrics':b.s.metrics(new),'raw_metrics':b.s.metrics(raw),'emitter_span':[2258,len(rr)-154],'ci1_bad_sites':ci1_bad_sites(rr),'seconds':time.monotonic()-started,'outside_paths_unchanged':True}
 results.append(rec);print(json.dumps({k:v for k,v in rec.items()if k not in('formula','tokens')}),flush=True)
(H/'as-boolean-result.json').write_text(json.dumps({'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'variants':results,'Boolean_truth_cases':8,'scope':'Root Boolean identity rewrite in classical source, then exact-word/CFG layout; conventional schema semantics require separate review. No allocation.'},indent=2)+'\n')
