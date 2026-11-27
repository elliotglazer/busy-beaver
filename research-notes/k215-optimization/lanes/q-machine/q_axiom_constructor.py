"""Complete QH1 opcode-0 path: parse selector and construct literal formula.

Source output r4 is the frozen sentinel stream code of Q_AXIOMS[index].
The checker accelerates only CFG-verified simple counter loops, exactly.
It never substitutes a literal output for executing the emitted source.
"""
from pathlib import Path
import hashlib,json
import binary_parser_core as b
import formula_parser_core as fp
import gamma_value_core as gv
import quantified_q as qh
s=b.s;CI=b.CI;seq=b.seq;HERE=Path(__file__).parent


def constant_formula(bits):
 """Pre r4=r6=0. Emit Code(bits) into r4; all other registers preserved."""
 commands=[CI(4)]
 for bit in reversed(bits):
  commands.append(gv.double_value())
  if bit=='1':commands.append(CI(4))
 return seq(*commands)


def selected_axiom():
 """Pre r4 in 0..6, r6=0. Return exact formula code in r4."""
 error=seq(b.clear(0),b.clear(4),b.clear(5),b.clear(6))
 result=error
 for formula in reversed(qh.Q_AXIOMS):
  result=b.if_dec(4,result,constant_formula(qh.formula_bits(formula)))
 return result


def q_axiom_constructor():
 return seq(gv.q_axiom_record(),b.if_dec(5,seq(CI(5),selected_axiom()),b.clear(1)))


def linear_loops(cfg):
 """Prove a simple positive counter cycle by inspecting every CFG edge.
 A cycle decrements its head register once and only increments other
 registers or takes identity edges before returning to the same head.
 For n>0, n repetitions have exactly n times its effect and cost.
 """
 result={}
 for head,(effect,targets) in enumerate(cfg):
  if effect[0]!='decrement':continue
  counter=effect[1];pc=targets[1];seen={head};increments={};cost=1
  while pc not in seen:
   seen.add(pc);effect,nexts=cfg[pc];cost+=1
   if effect[0]=='increment' and effect[1]!=counter:
    increments[effect[1]]=increments.get(effect[1],0)+1
   elif effect[0]!='identity':break
   if len(nexts)!=1:break
   pc=nexts[0]
  else:
   if pc==head:result[head]=(counter,increments,cost)
 return result


def accelerated_runner(tree):
 rows,cfg=fp.graph(tree);loops=linear_loops(cfg)
 def run(initial,logical_limit,host_limit=2000000):
  regs=list(initial);pc=0;steps=0;accelerations=0
  for host_steps in range(host_limit):
   if steps>logical_limit:raise AssertionError(('Source bound exceeded',steps,logical_limit))
   effect,nexts=cfg[pc];op=effect[0]
   if op=='halt':return regs,steps,accelerations,host_steps
   if pc in loops and regs[loops[pc][0]]:
    counter,incs,cost=loops[pc];n=regs[counter];regs[counter]=0
    for target,multiple in incs.items():regs[target]+=multiple*n
    steps+=cost*n;accelerations+=1
    # The next iteration executes the head's actual zero branch.
    continue
   steps+=1
   if op=='increment':regs[effect[1]]+=1;pc=nexts[0]
   elif op=='decrement':
    r=effect[1]
    if regs[r]:regs[r]-=1;pc=nexts[1]
    else:pc=nexts[0]
   else:pc=nexts[0]
  raise AssertionError(('Host step limit exceeded',initial,host_limit))
 return run,len(loops)


def literal_cost(bits):
 value=1;cost=1
 for digit in reversed(bits):
  cost+=10*value+2+int(digit);value=2*value+int(digit)
 return value,cost


def main():
 # Validate accelerated loop semantics against literal small-step execution.
 accelerator_cases=0
 for tree,inputs in [(gv.double_value(),[[11,13,17,19,n,23,0,37,91] for n in range(65)]),
                     (gv.gamma_value(),[[n,0,0,0,0,0,0,37,91] for n in range(257)])]:
  fast,_=accelerated_runner(tree);slow=fp.runner(tree)
  for initial in inputs:
   limit=150*(initial[0]+initial[4]+1)
   actual,cost,*_=fast(initial,limit);expected,expected_cost=slow(initial,limit)
   assert actual==expected and cost==expected_cost
   accelerator_cases+=1
 literal_rows=[]
 for index,formula in enumerate(qh.Q_AXIOMS):
  bits=qh.formula_bits(formula);value,cost=literal_cost(bits)
  fast,count=accelerated_runner(constant_formula(bits))
  initial=[123,0,0,0,0,1,0,37,91]
  final,steps,accelerations,_=fast(initial,cost)
  expected=initial.copy();expected[4]=qh.certificate_code(bits)
  assert final==expected and value==expected[4] and steps==cost
  reader=qh.Reader(qh.bits_from_code(value));assert reader.formula()==formula
  assert reader.at==len(bits)
  literal_rows.append({'index':index,'bits':bits,'bit_length':len(bits),'code':value,
                       'exact_constructor_steps':cost,'accelerated_cycles':accelerations})
 max_literal_cost=max(row['exact_constructor_steps'] for row in literal_rows)
 overhead=max_literal_cost+50
 tree=q_axiom_constructor();assert s.boundary(tree)==(0,0,False)
 assert all(not(op in ('CI','CD') and arg in (7,8)) for _,op,arg in s.sites(tree))
 fast,loops=accelerated_runner(tree)
 extras=[]
 for n in range(13):
  bits=qh.line_bits((0,n))
  extras.extend(qh.certificate_code(bits+suffix) for suffix in ('','0','10'))
  extras.append(qh.certificate_code(bits[:-1]))
 cases=successes=maximum_steps=maximum_host=0
 for code in list(range(2049))+extras:
  tail,n,good=gv.reference(code,True)
  value=qh.certificate_code(qh.formula_bits(qh.infer((0,n),[]))) if good else 0
  actual,steps,accelerations,host_steps=fast([code,0,0,0,0,0,0,37,91],300*(code+1)+overhead)
  assert actual==[tail,0,0,0,value,good,0,37,91],(code,actual,(tail,value,good))
  cases+=1;successes+=good;maximum_steps=max(maximum_steps,steps);maximum_host=max(maximum_host,host_steps)
 raw=(json.dumps(s.sites(tree),separators=(',',':'))+'\n').encode('ascii')
 (HERE/'q-axiom-constructor.sites.json').write_bytes(raw)
 report={'status':'PASS_QH1_COMPLETE_Q_AXIOM_RECORD_PATH','cases':cases,'valid_records':successes,
         'exhaustive_numeric_range':[0,2048],'targeted_cases':len(extras),
         'accelerator_vs_literal_small_step_cases':accelerator_cases,
         'all_literal_constructors_checked':literal_rows,'verified_linear_cycles':loops,
         'source_sha256':hashlib.sha256(raw).hexdigest(),'metrics':s.metrics(tree),
         'source_step_bound':f'300*(p+1)+{overhead}',
         'maximum_tested_source_steps':maximum_steps,'maximum_tested_host_steps':maximum_host,
         'precondition':'r0 arbitrary; r1..r6=0; r7,r8 arbitrary',
         'postcondition':'success: r0 exact suffix,r4 literal selected Q axiom formula code,r5=1; failure: r0=r4=r5=0; r1,r2,r3,r6=0; r7,r8 unchanged',
         'scope':'Complete source-level opcode-0 record path. No physical allocation, kernel theorem, or full proof checker.'}
 (HERE/'q-axiom-constructor-check.json').write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps(report))


if __name__=='__main__':main()
