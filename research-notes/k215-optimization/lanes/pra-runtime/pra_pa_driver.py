"""PRA12 ground Horn source in the native PA196 enumeration driver."""
from pathlib import Path
import hashlib,json,sys,time
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent;P=L/'pra-machine'
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'))
import baseline as e
from pa_word_dp import optimize
s,sp=e.s,e.sp
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
pins={'pra_iter12_emitter.py':'c5f3ff5f017da3517935fe9965d50f95fc0f86602d3a5aaa13cfc402bcd3b3f3','pra_iter_horn12.py':'a14d7a6b8323471922456745eb66d0373e1b155ce293a01955512bd83dda7279','pra-pa-padded-native.sites.json':'49a7ebd29f55a0cb9ad1ddc931dc5620a4a1abfb565919b5c06ef9b41da43af6'}
for p,h in pins.items():assert sha(P/p)==h,(p,sha(P/p))
axes=json.loads((P/'pra-iter12-axioms.json').read_text());assert len(axes)==12
F=('E','0','1');bridge=('I',F,'1');axioms=axes+[['falsity_bridge',bridge]]
inc=('CI',1);pair4=e.mac['I']
mac={'a':e.mac['b'],'b':e.mac['a'],'c':e.mac['c'],'I':pair4,'C':pair4,'E':e.mac['E'],'P':e.mac['E'],'R':sp.serial([pair4,inc,inc])}
for n in (0,1,2,5,9):mac[str(n)]=sp.serial([e.mac['Z']]+[inc]*n)
def tokens(t):return [t] if isinstance(t,str) else tokens(t[1])+tokens(t[2])+[t[0]]
def balance(xs):
 if len(xs)==1:return xs[0]
 k=len(xs)//2;return balance(xs[:k]),balance(xs[k:])
def enc(t,env,new):
 if isinstance(t,str):return int(t) if t.isdigit() else env[t]
 op,a,b=t;a,b=enc(a,env,new),enc(b,env,new);p=(a+b)*(a+b+1)//2+b
 return {'C':4*p,'P':4*p+3,'R':4*p+2,'I':(4 if new else 2)*p,'E':(4 if new else 2)*p+(3 if new else 1)}[op]
def main():
 ts=[t for _,f in axioms for t in tokens(f)]
 emitter=balance([mac[t] for t in ts]);start=503;end=start+sp.size(emitter)
 source=sp.apply_closed_splices(e.tree,{(503,3658):emitter});rawmetrics=s.metrics(source)
 e.mac=mac;beg=time.monotonic();out=optimize(source,start,end,ts,width=1)
 assert s.graph_intervals(s.sites(out))==s.graph_intervals(s.sites(source))
 out=sp.apply_closed_splices(out,{(50,131):mac['2']});rows=s.sites(out)
 assert s.graph_intervals(rows)==s.graph_arithmetic(rows)[0]
 original={p:(o,a) for p,o,a in e.rows if not p.startswith('10101001')};result={p:(o,a)for p,o,a in rows if not p.startswith('10101001')};assert result==original
 raw=s.compact(rows);(H/'pra-native-pa.sites.json').write_bytes(raw)
 assert enc(F,{},False)==5 and enc(F,{},True)==11 and enc(bridge,{},True)==316
 report={'status':'EXACT_SOURCE_CONSTRUCTION_NOT_RUNTIME_OR_KERNEL_PROOF','reference_pins':pins,'schema_json_sha256':sha(P/'pra-iter12-axioms.json'),'source_sha256':hashlib.sha256(raw).hexdigest(),'source':str(H/'pra-native-pa.sites.json'),'before':rawmetrics,'metrics':s.metrics(out),'schema_families':12,'emitted_rows':13,'stack_heads':14,'emitter_tokens':len(ts),'old_target':5,'recoded_target':11,'new_halt_target':1,'bridge':316,'seconds':time.monotonic()-beg,'all_outside_AX_paths_unchanged':True,'axioms':axioms,'scope':'Original12 Horn schemas, formula-only recoding I=4pair/E=4pair+3, retained generic rho8, dummy2, appended target11->1 bridge. No change to PRA term codes or frozen sources.'}
 (H/'pra-native-pa-source.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items()if k not in('axioms','reference_pins')}),flush=True)
if __name__=='__main__':main()
