"""Exact suffix replacement audit with bounded arbitrary-input calibration."""
from pathlib import Path
import json,sys
R=Path(__file__).resolve().parent
sys.path.insert(0,r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/emitter-sharing')
import source_language as s
old=json.loads((R/'mp-no-zero-push207.sites.json').read_text())
new=json.loads((R/'mp-transfer208.sites.json').read_text())
og=s.graph_intervals(old);ng=s.graph_intervals(new)
assert len(old)==4322 and len(new)==4318
assert old[4302][0]=='10101011100' and old[4309][0]=='101011'
assert new[4302:4305]==[['1010101110','CD',4],['10101011110','CI',1],['10101011111','CC',2]]
assert ng==s.graph_arithmetic(new)[0]
def reindex(i):
    if i==4302:return i
    assert not 4302<i<4309
    return i if i<4302 else i-4
incoming=[]
for i,(op,ts)in enumerate(og):
    if 4302<=i<4309:continue
    j=reindex(i);assert old[i][1:]==new[j][1:]
    for t in ts:
        if 4302<=t<4309:incoming.append([i,t]);assert t==4302
    assert ng[j]==[op,[reindex(t)for t in ts]],(i,og[i],ng[j])
assert incoming==[[4296,4302]]
checked=0;maximum=0
for e in range(13):
 for h in range(13):
  for d in range(8):
   for w in range(8):
    regs=[0,e,w,0,d,h,0,0,0];pc=4289
    for tick in range(10000):
     if pc==4305:break
     _,op,arg=new[pc];targets=ng[pc][1]
     if op=='CI':regs[arg]+=1;pc=targets[0]
     elif op=='CD':
      zero=regs[arg]==0
      if not zero:regs[arg]-=1
      pc=targets[0 if zero else 1]
     else:assert op in('CC','CB');pc=targets[0]
    else:raise ValueError('fuel')
    assert regs==[0,d if e==h else 0,w,0,0 if e==h else d,0,0,0,0]
    checked+=1;maximum=max(maximum,tick)
report={'status':'PASS','incoming_to_replaced_interval':incoming,'all_external_source_edges_preserved_under_reindexing':True,'replaced_copy_interval':[4302,4309],'new_move_interval':[4302,4305],'finite_cases':checked,'maximum_register_steps':maximum,'suffix_contract':'At old pc4289 with T=e,W=w,D=d,H=h,S6=S7=0, new success returns (T,W,D,H)=(d,w,0,0); failure returns(0,w,d,0).'}
(R/'mp-transfer208-source-check.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
