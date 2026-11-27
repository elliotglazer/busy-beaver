from pathlib import Path
import json,sys
here=Path(__file__).resolve().parent;sys.path.insert(0,str(here.parent));from return_pop_probe import e
old=e.rows;new=json.loads((here/"pa196-vac-choice.sites.json").read_bytes())
ed=[(2258,2504,0),(2584,2664, len(new)-len(old)+246+80+27),(3584,3611,0)]
before=e.sp.cfg_intervals(old);after=e.sp.cfg_intervals(new)
def relocate(pc):return pc+sum(length-(b-a) for a,b,length in ed if pc>=b)
held=0
for i,(op,reg,jumps) in enumerate(before):
 if any(a<=i<b for a,b,l in ed):continue
 for j in jumps:assert not any(a<j<b for a,b,l in ed),(i,j)
 spot=relocate(i)
 assert after[spot]==(op,reg,tuple(map(relocate,jumps))),(i,spot,after[spot])
 held+=1
print(held,ed)
r=json.loads((here/"PA184-RECEIPT.json").read_bytes());r["vac_choice_source_control"]={"retained_instructions_checked":held,"splices_old_start_old_end_new_length":ed,"interior_external_edges":0}
(here/"PA184-RECEIPT.json").write_text(json.dumps(r,indent=2)+'\n')
