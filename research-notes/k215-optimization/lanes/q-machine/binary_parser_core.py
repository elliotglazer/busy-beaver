"""Low-level binary stream reader in the exact M6 register source language.
Only bounded tests run by default. Source helpers use CI/CD/CB/CC primitives.
"""
from pathlib import Path
import sys,json,hashlib
HERE=Path(__file__).parent
sys.path.insert(0,str(HERE.parent/'emitter-sharing'))
import source_language as s
CI=lambda r:('CI',r)
CD=lambda r:('CD',r)
CB=lambda n:('CB',n)
CC=lambda n:('CC',n)
CH=('CH',None)
def seq(*xs):
 assert xs
 return xs[0]if len(xs)==1 else(xs[0],seq(*xs[1:]))
def loop_dec(r,body):return CD(r),(body,CC(2))
def if_dec(r,positive,zero):return (CD(r),(positive,CB(1))),zero

def pop_binary(input_reg=0,quotient_reg=1,bit_reg=2):
 """Pre:q=b=0. Post:input=floor(old/2),q=0,b=old mod2.
 Exactly4*old+2 register steps, independent of other registers.
 """
 assert len({input_reg,quotient_reg,bit_reg})==3
 halve=loop_dec(input_reg,if_dec(input_reg,CI(quotient_reg),CI(bit_reg)))
 restore=loop_dec(quotient_reg,CI(input_reg))
 return halve,restore

def execute(tree,registers,limit=1000000):
 program=(tree,CH);rows=s.sites(program)
 cfg,checks=s.graph_arithmetic(rows);assert cfg==s.graph_intervals(rows)
 at=0;registers=list(registers)
 for steps in range(limit):
  (op,*args),nexts=cfg[at]
  if op=='halt':return registers,steps
  if op=='increment':registers[args[0]]+=1;at=nexts[0]
  elif op=='decrement':
   r=args[0]
   if registers[r]:registers[r]-=1;at=nexts[1]
   else:at=nexts[0]
  else:at=nexts[0]
 raise AssertionError('Execution bound exceeded')

def main():
 tree=pop_binary();assert s.boundary(tree)==(0,0,False)
 cases=0
 for n in range(257):
  initial=[n,0,0,3,4,5,6,7,8]
  final,steps=execute(tree,initial)
  assert final==[n//2,0,n%2,3,4,5,6,7,8],(n,final)
  assert steps==4*n+2,(n,steps)
  cases+=1
 raw=(json.dumps(s.sites(tree),separators=(',',':'))+'\n').encode('ascii')
 (HERE/'binary-pop.sites.json').write_bytes(raw)
 report={'status':'PASS_EXACT_BINARY_POP_CORE','cases':cases,'metrics':s.metrics(tree),'source_sha256':hashlib.sha256(raw).hexdigest(),
 'precondition':'quotient_register=bit_register=0; input arbitrary natural',
 'postcondition':'input=floor(oldinput/2),quotient=0,bit=oldinput mod2; all other registers unchanged',
 'exact_source_steps':'4*oldinput+2',
 'scope':'Concrete closed M6 register source and bounded checks. General proof is the loop invariant in parser-resource-contract.txt; no new binary table compiled.'}
 (HERE/'binary-pop-check.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
if __name__=='__main__':main()

def clear(r):return CD(r),CC(1)
def gamma_skip():
 """ABI: r0=input; r1..r6=0; r7/r8 preserved.
 Return:r0=unread input,r4=number of pops,r5=success0/1;
 r1,r2,r3,r6=0. Invalid/incomplete input returns r0=r5=0.
 """
 pop=seq(pop_binary(),CI(4))
 nop=clear(1) # r1 is zero at every use.
 prefix_good=seq(CI(0),if_dec(2,nop,seq(CI(3),CI(6))))
 prefix_bad=seq(clear(5),clear(2))
 prefix=loop_dec(6,seq(pop,if_dec(0,prefix_good,prefix_bad)))
 payload_good=seq(CI(0),clear(2))
 payload_bad=seq(clear(5),clear(2),clear(3))
 payload_step=if_dec(5,seq(CI(5),pop,if_dec(0,payload_good,payload_bad)),clear(3))
 payload=loop_dec(3,payload_step)
 return seq(CI(5),CI(6),prefix,payload)

def stack_code(bits):
 n=1
 for bit in reversed(bits):n=2*n+int(bit)
 return n

def gamma_reference(code):
 original=code;count=0;k=0
 while True:
  bit=code%2;code//=2;count+=1
  if code==0:return 0,count,0
  if bit:break
  k+=1
 for _ in range(k):
  bit=code%2;code//=2;count+=1
  if code==0:return 0,count,0
 return code,count,1

def check_gamma():
 tree=gamma_skip();assert s.boundary(tree)==(0,0,False)
 cases=0;maximum_ratio=0;maximum_steps=0
 for code in range(513):
  final,steps=execute(tree,[code,0,0,0,0,0,0,7,8])
  tail,count,good=gamma_reference(code)
  assert final==[tail,0,0,0,count,good,0,7,8],(code,final,(tail,count,good))
  assert steps<=100*(code+1),(code,steps)
  maximum_ratio=max(maximum_ratio,steps/(code+1));maximum_steps=max(maximum_steps,steps);cases+=1
 raw=(json.dumps(s.sites(tree),separators=(',',':'))+'\n').encode('ascii')
 (HERE/'gamma-skip.sites.json').write_bytes(raw)
 report={'status':'PASS_LOW_LEVEL_GAMMA_CHECKER','cases':cases,'metrics':s.metrics(tree),'source_sha256':hashlib.sha256(raw).hexdigest(),
 'precondition':'r1..r6=0; r0 arbitrary natural; r7/r8 unrestricted and preserved',
 'postcondition':'consume one complete Elias gamma token or report incomplete; r4 counts popped bits; r5 success; scratch cleared',
 'uniform_source_step_bound':'100*(input+1)',
 'maximum_tested_ratio':maximum_ratio,'maximum_tested_steps':maximum_steps,
 'scope':'Concrete M6 register parser core and bounded differential checks. General bound derived in parser-resource-contract.txt; not a kernel theorem.'}
 (HERE/'gamma-skip-check.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))

if __name__=='__main__':check_gamma()
