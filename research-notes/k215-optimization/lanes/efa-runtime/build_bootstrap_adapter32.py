from pathlib import Path
import sys,json,hashlib
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parent/'formula-encoding/pa196-backend'));sys.path.insert(0,str(HERE.parent/'physical-folds'))
import baseline as p
from ci1_tail_guard import ci1_bad_sites
base=json.loads((HERE/'efa20-left-inc6.sites.json').read_text());c0=p.s.tree(base)
inc=('CI',1);powers={1:inc}
for n in(2,4,8,16,32):powers[n]=(powers[n//2],powers[n//2])
constant=(powers[8],(powers[8],powers[16]))
clear=lambda r:(('CD',r),('CC',1))
pre=p.sp.serial([clear(2),clear(5),clear(8),constant,clear(1)])
new=(p.tree[0],(pre,(('CI',0),(('CI',0),(c0,('CC',1))))))
rows=p.s.sites(new);cfg=p.s.graph_intervals(rows);assert cfg==p.s.graph_arithmetic(rows)[0]
offset=p.sp.size(p.tree[0])+p.sp.size(pre)+2;end=offset+len(base)
assert rows[end][1:]==['CC',1]and cfg[end]==[['identity'],[offset]]
for i,(effect,dest)in enumerate(p.s.graph_intervals(base)):
 eff,targets=cfg[offset+i];assert eff==effect
 assert [offset if j==end else j for j in targets]==[j+offset for j in dest]
 assert all(offset<=j<=end for j in targets)
assert [r[1:]for r in rows[offset:end]]==[r[1:]for r in base]
regs=[0,0,1,0,0,1,0,0,2];pc=25;steps=decrements=0;visited=[]
while pc!=offset:
 assert 25<=pc<offset and steps<1000
 effect,targets=cfg[pc];op=effect[0];visited.append(pc)
 if op=='increment':regs[effect[1]]+=1;pc=targets[0]
 elif op=='decrement':
  r=effect[1]
  if regs[r]:regs[r]-=1;decrements+=1;pc=targets[1]
  else:pc=targets[0]
 else:assert op=='identity';pc=targets[0]
 steps+=1
assert regs==[2,0,0,0,0,0,0,0,0]and decrements==36
assert not ci1_bad_sites(rows)
out=HERE/'efa20-bootstrap-adapter32.sites.json';out.write_bytes(p.s.compact(rows))
report={'source_sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'metrics':p.s.metrics(new),'adapter_entry':25,'C0_entry':offset,'C0_continuation':end,'initial_logical_registers':[0,0,1,0,0,1,0,0,2],'final_logical_registers':regs,'adapter_source_steps':steps,'nonzero_decrements':decrements,'predicted_initial_gap':21,'predicted_final_gap':57,'complete_C0_word_CFG_identity':True,'canonical_CI1_guard':True,'scope':'Source-level finite adapter and closed C0-loop correspondence. Literal startup and runtime not yet checked.'}
(HERE/'bootstrap-adapter32-source.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
