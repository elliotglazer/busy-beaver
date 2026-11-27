"""Combine the PRA Horn emitter with the exact existing C0 AX/MP driver."""
import sys,json,time,hashlib
from pathlib import Path
import pra_iter12_emitter as p
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'q-machine'))
import c0_driver as d
import pra_safe_word_dp as word_dp
inc=('CI',1)
mac={k:d.mac[k] for k in ('a','b','c','readA','readB')}
for n in (0,1,5,9):mac[str(n)]=d.mac['Z'] if n==0 else p.sp.serial([d.mac['Z']]+[inc]*n)
mac['I']=d.mac['I'];mac['E']=(d.mac['I'],inc)
mac['C']=p.e.mac['I']
mac['R']=p.sp.serial([mac['C'],inc,inc])
mac['P']=p.sp.serial([mac['C'],inc,inc,inc])
words=['readB','readA']+[t for _,f in p.axioms13 for t in p.tokens(f)]
p.e.mac=mac
replacement=p.sp.serial([mac[t] for t in words])
full=p.sp.apply_closed_splices(d.base,{(41,3037):replacement})
assert p.s.graph_intervals(p.s.sites(full))==p.s.graph_arithmetic(p.s.sites(full))[0]
started=time.monotonic()
try:
 best=word_dp.optimize(d.base,41,3037,words,width=1,zero_bound=6)
 status='OPTIMIZED'
except (RuntimeError,ValueError) as err:
 best=full;status='BASELINE_ONLY: '+str(err)
rows=p.s.sites(best)
assert p.s.graph_intervals(rows)==p.s.graph_arithmetic(rows)[0]
out=Path(__file__).parent
payload=p.s.compact(rows)
(out/'pra-iter12-cd2safe-driver.sites.json').write_bytes(payload)
report={'status':status,'target':5,'theory':'12-template finite iteration ground Horn PRA',
        'replacement_interval':[41,3037],'unchanged_driver':'C0 raw201 source',
        'baseline':p.s.metrics(full),'candidate':p.s.metrics(best),
        'graph_agreement':True,'seconds':time.monotonic()-started,
        'source_sha256':hashlib.sha256(payload).hexdigest(),
        'literal_binary_tm':False,'state_count':None,
        'open':['full source contract proof','fair enumeration calibration','literal table generation and runtime proof']}
(out/'pra-iter12-cd2safe-driver-result.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps(report,indent=2))
