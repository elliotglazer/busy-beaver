"""Exact Elias-gamma value decoding in the frozen QH1 M6 stream ABI.

Output r4 is the natural n, not n+1. r7 and r8 are caller registers.
The optional record component recognizes opcode 0 with Q-axiom index <7.
Neither component constructs a derived formula or checks an entire proof.
"""
from pathlib import Path
import hashlib,json
import binary_parser_core as b
import formula_parser_core as fp
import quantified_q as qh
s=b.s; CI=b.CI; seq=b.seq
HERE=Path(__file__).parent


def double_value():
 """With r6=0, replace r4=v by 2v and restore r6=0."""
 return seq(b.loop_dec(4,seq(CI(6),CI(6))),b.loop_dec(6,CI(4)))


def gamma_value():
 """Pre r1..r6=0. Success: r0=suffix,r4=n,r5=1; r7/r8 preserved.
 Failure: r0=r4=r5=0. All remaining working registers are zero.
 """
 nop=b.clear(1)
 prefix_good=seq(CI(0),b.if_dec(2,nop,seq(CI(3),CI(6))))
 prefix_bad=seq(b.clear(5),b.clear(2))
 prefix=b.loop_dec(6,seq(b.pop_binary(),b.if_dec(0,prefix_good,prefix_bad)))
 # n tracks the value of the already-read binary suffix with leading 1,
 # minus 1. Reading digit d updates n to 2*n+1+d, so no final decrement.
 payload_good=seq(CI(0),double_value(),CI(4),b.if_dec(2,CI(4),nop))
 payload_bad=seq(b.clear(5),b.clear(2),b.clear(3),b.clear(4))
 payload_step=b.if_dec(5,seq(CI(5),b.pop_binary(),
                           b.if_dec(0,payload_good,payload_bad)),b.clear(3))
 return seq(CI(5),CI(6),prefix,b.loop_dec(3,payload_step))


def q_axiom_record():
 """Recognize exactly opcode 0000 followed by gamma(n), n<7.
 Same output ABI as gamma_value; other opcodes are rejected, not dispatched.
 """
 error=seq(b.clear(0),b.clear(2),b.clear(4),b.clear(5),b.clear(6))
 restore=b.loop_dec(6,CI(4))
 guard=error
 for _ in range(7):
  guard=b.if_dec(4,seq(CI(6),guard),restore)
 body=seq(gamma_value(),b.if_dec(5,seq(CI(5),guard),error))
 for _ in range(4):
  body=seq(b.pop_binary(),b.if_dec(0,seq(CI(0),b.if_dec(2,error,body)),error))
 return body


def reference(code,record=False):
 try:
  bits=qh.bits_from_code(code);reader=qh.Reader(bits)
  if record and reader.take(4)!='0000':raise qh.Invalid('Different opcode')
  value=reader.natural()
  if record and value>=7:raise qh.Invalid('Unknown Q axiom')
  return qh.certificate_code(bits[reader.at:]),value,1
 except qh.Invalid:return 0,0,0


def check(name,tree,record,bound,extras):
 assert s.boundary(tree)==(0,0,False)
 assert all(not(op in ('CI','CD') and arg in (7,8)) for _,op,arg in s.sites(tree))
 run=fp.runner(tree);cases=successes=maximum=0;ratio=0
 for code in list(range(4097))+extras:
  tail,value,good=reference(code,record)
  final,steps=run([code,0,0,0,0,0,0,37,91],bound*(code+1))
  assert final==[tail,0,0,0,value,good,0,37,91],(name,code,final,(tail,value,good))
  cases+=1;successes+=good;maximum=max(maximum,steps);ratio=max(ratio,steps/(code+1))
 raw=(json.dumps(s.sites(tree),separators=(',',':'))+'\n').encode('ascii')
 (HERE/(name+'.sites.json')).write_bytes(raw)
 report={'status':'PASS_LOW_LEVEL_'+name.upper().replace('-','_'),'cases':cases,
         'exhaustive_numeric_range':[0,4096],'targeted_cases':len(extras),'valid_prefixes':successes,
         'source_sha256':hashlib.sha256(raw).hexdigest(),'metrics':s.metrics(tree),
         'source_step_bound':str(bound)+'*(p+1)','maximum_tested_steps':maximum,
         'maximum_tested_ratio':ratio,'caller_registers_preserved':[7,8],
         'precondition':'r0 arbitrary; r1..r6=0; r7,r8 arbitrary',
         'postcondition':'success: r0 exact suffix,r4 decoded n,r5=1; failure: r0=r4=r5=0; r1,r2,r3,r6=0; r7,r8 unchanged',
         'scope':'Closed M6 source, exact suffix/value differential tests, no physical allocation or kernel theorem.'}
 (HERE/(name+'-check.json')).write_text(json.dumps(report,indent=2)+'\n')
 return report


def main():
 # Check the arithmetic helper independently, including its exact cost.
 run=fp.runner(double_value())
 for value in range(65):
  initial=[11,13,17,19,value,23,0,37,91]
  final,steps=run(initial,10*value+3)
  expected=initial.copy();expected[4]=2*value
  assert final==expected and steps==10*value+2,(value,final,steps)
 gamma_extras=[];record_extras=[]
 for n in range(32):
  token=qh.gamma(n)
  gamma_extras.extend([qh.certificate_code(token+'10'),qh.certificate_code(token[:-1])])
 for n in range(13):
  bits=qh.line_bits((0,n))
  record_extras.extend([qh.certificate_code(bits+'10'),qh.certificate_code(bits[:-1])])
 reports=[check('gamma-value',gamma_value(),False,150,gamma_extras),
          check('q-axiom-record',q_axiom_record(),True,300,record_extras)]
 print(json.dumps({'double_value_exact_cost_cases':65,'components':reports}))


if __name__=='__main__':main()
