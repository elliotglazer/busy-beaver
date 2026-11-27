"""Structural register-conjugation audit for the direct28-leaf Q macro."""
from pathlib import Path
import json,hashlib,sys
sys.dont_write_bytecode=True
from k_direct_q31 import e,s,sp,rename
H=Path(__file__).resolve().parent
swap={6:7,7:6}

def main():
 variants=[];rows_checked=0
 for i,k in((3,'Lc'),(4,'Lb'),(5,'La')):
  old=e.mac[k];copy=rename(old,swap)
  # No old copy instruction mentions7. The full swap is exactly the proposed
  # one-way scratch rename in this particular block.
  assert copy==rename(old,{6:7})
  g=s.graph_intervals(s.sites(old));h=s.graph_intervals(s.sites(copy))
  assert len(g)==len(h)==7
  for(op,ds),(np,nd)in zip(g,h):
   want=[op[0],swap.get(op[1],op[1])]if op[0]in('increment','decrement')else op
   assert np==want and nd==ds;rows_checked+=1
  macro=sp.serial([e.N['node37'],copy,e.N['node64'],('CI',1),('CI',1)])
  assert sp.size(macro)==28 and s.boundary(macro)==(0,0,False)
  full=sp.serial([macro,('CH',None)]);assert s.graph_intervals(s.sites(full))==s.graph_arithmetic(s.sites(full))[0]
  touched={a for _,op,a in s.sites(macro)if op in('CI','CD')};assert touched=={1,i,6,7}
  raw=s.compact(s.sites(macro));file=H/f'k-direct-q28-register{i}.sites.json';file.write_bytes(raw)
  variants.append({'binder_register':i,'leaves':28,'source_sha256':hashlib.sha256(raw).hexdigest(),'touched_registers':sorted(touched),'metrics':s.metrics(macro)})
 out={'status':'DIRECT_Q28_STRUCTURAL_CONJUGATION_PASS','copy_rows_checked':rows_checked,'copy_permutation':{'6':7,'7':6},'precondition':'i in{3,4,5};reg6=reg7=0;all other registers arbitrary','postcondition':'reg1=4*pair(old_reg1,old_reg_i)+2;every other register unchanged','prior_pair_and_move_proof':'k-direct-q31-contract.txt','variants':variants,'scope':'Uniform proof by exact copy conjugation and previously checked move/pair contracts; no duplicated whole diagnostic, source integration or state allocation.'}
 (H/'k-direct-q28-result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
if __name__=='__main__':main()
