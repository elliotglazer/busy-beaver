"""Frozen20 EFA ground Horn source in the native PA196 driver."""
from pathlib import Path
import hashlib,json,sys,time
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent;P=L/'efa-machine'
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'))
import baseline as e
from pa_word_dp import optimize
s,sp=e.s,e.sp
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
pins={'efa_sum.py':'47a59d3ae81d046ea9a18a3f1aaa503ff1c9d5d75659c8643eb653b98a883b41','efa-sum-optimized.sites.json':'f848082e5815da43ff2821645b1ccca661de5e066466ca2dcef36806658f76d9'}
for p,h in pins.items():assert sha(P/p)==h,(p,sha(P/p))
assert sha(P/'efa-sum-formulas.json')=='9382ec822c32c5d447a709c19b94a8de19710e19d70fabc7d3b10e32f4836917'
axes=json.loads((P/'efa-sum-formulas.json').read_text());assert len(axes)==20
F=('E','0',('C','1','0'));bridge=('I',F,'1');axioms=axes+[bridge]
inc=('CI',1);pair4=e.mac['I']
mac={'a':e.mac['b'],'b':e.mac['a'],'c':e.mac['c'],'I':pair4,'C':pair4,'E':e.mac['E'],'P':e.mac['E'],'BR':sp.serial([pair4,inc,inc])}
def balance(xs):
 if len(xs)==1:return xs[0]
 k=len(xs)//2;return balance(xs[:k]),balance(xs[k:])
mac['0']=e.mac['Z'];mac['1']=(e.mac['Z'],inc);mac['2']=sp.serial([e.mac['Z'],inc,inc]);four=((inc,inc),(inc,inc))
for n in(5,9,13,17,21):mac[str(n)]=(mac['1'],balance([four]*((n-1)//4)))
def tokens(t):return[t]if isinstance(t,str)else tokens(t[1])+tokens(t[2])+[t[0]]
def enc(t,env,new):
 if isinstance(t,str):return int(t)if t.isdigit()else env[t]
 op,a,b=t;a,b=enc(a,env,new),enc(b,env,new);p=(a+b)*(a+b+1)//2+b
 return{'C':4*p,'P':4*p+3,'BR':4*p+2,'I':(4 if new else 2)*p,'E':(4 if new else 2)*p+(3 if new else 1)}[op]
def main():
 ts=[t for f in axioms for t in tokens(f)];emitter=balance([mac[t]for t in ts]);start=503;end=start+sp.size(emitter)
 source=sp.apply_closed_splices(e.tree,{(503,3658):emitter});rawmetrics=s.metrics(source)
 e.mac=mac;beg=time.monotonic()
 first=[t for f in axioms[:10]for t in tokens(f)];second=[t for f in axioms[10:]for t in tokens(f)]
 middle=start+sum(sp.size(mac[t])for t in first)
 out=optimize(source,start,middle,first,width=1)
 out=optimize(out,middle,end,second,width=1)
 assert s.graph_intervals(s.sites(out))==s.graph_intervals(s.sites(source))
 out=sp.apply_closed_splices(out,{(50,131):mac['2']});rows=s.sites(out);assert s.graph_intervals(rows)==s.graph_arithmetic(rows)[0]
 original={p:(o,a)for p,o,a in e.rows if not p.startswith('10101001')};result={p:(o,a)for p,o,a in rows if not p.startswith('10101001')};assert result==original
 raw=s.compact(rows);(H/'efa-native-pa.sites.json').write_bytes(raw)
 assert enc(F,{},False)==29 and enc(F,{},True)==59 and enc(bridge,{},True)==7324
 report={'status':'EXACT_SOURCE_CONSTRUCTION_NOT_RUNTIME_OR_KERNEL_PROOF','reference_pins':pins,'schema_json_sha256':sha(P/'efa-sum-formulas.json'),'source_sha256':hashlib.sha256(raw).hexdigest(),'source':str(H/'efa-native-pa.sites.json'),'before':rawmetrics,'metrics':s.metrics(out),'schema_families':20,'emitted_rows':21,'stack_heads':22,'emitter_tokens':len(ts),'old_target':29,'recoded_target':59,'new_halt_target':1,'bridge':7324,'seconds':time.monotonic()-beg,'all_outside_AX_paths_unchanged':True,'axioms':axioms,'scope':'Original20 Horn schemas, formula-only recoding I=4pair/E=4pair+3, retained generic rho8, dummy2, appended target59->1 bridge. No change to EFA term codes or frozen sources.'}
 (H/'efa-native-pa-source.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items()if k not in('axioms','reference_pins')}),flush=True)
if __name__=='__main__':main()
