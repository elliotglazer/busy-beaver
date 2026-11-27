from pathlib import Path
import sys,json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'formula-encoding'))
import encoding_experiment as e
s,sp=e.s,e.sp
original=sp.serial(sp.closed_forest(e.tree,4556,4590))
transfer=(('CD',7),((('CI',6),(('CI',3),('CI',3))),('CC',2)))
preserve=sp.apply_closed_splices(original,{(16,19):transfer})
early=(preserve,('CI',5))
assert s.boundary(early)==(0,0,False)
program=(early,('CH',None));rows=s.sites(program);cfg=s.graph_arithmetic(rows)[0];assert cfg==s.graph_intervals(rows)
cases=0
for a in range(5):
 for b in range(5):
  for c in range(5):
   for value in [0,1,2,9]:
    registers=[17,value,19,c,a,b,0,0,23];expected=registers.copy();expected[1]=0 if c in(a,b) else value;expected[3]=2*c;expected[4]=0;expected[5]=1
    pc=0
    for ticks in range(10000):
     effect,targets=cfg[pc]
     if effect[0]=='halt':break
     op,arg=effect if len(effect)==2 else(effect[0],None)
     if op=='increment':registers[arg]+=1;pc=targets[0]
     elif op=='decrement':
      if registers[arg]:registers[arg]-=1;pc=targets[1]
      else:pc=targets[0]
     else:pc=targets[0]
    else:raise AssertionError('No termination')
    assert registers==expected,(a,b,c,value,registers,expected)
    cases+=1
report={'cases':cases,'original_gate_leaves':sp.size(original),'early_gate_leaves':sp.size(early),'new_effect':'tw := 0 if original c equals a or b, otherwise tw; ac:=2*c; p1:=0;p2:=1; scratch:=0','scope':'Bounded macro simulation, not a quantified proof. Local loop invariant argument straightforward; integration into AX remains.'}
(HERE/'early-gate-source.json').write_bytes(s.compact(s.sites(early)));(HERE/'early-gate-result.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
