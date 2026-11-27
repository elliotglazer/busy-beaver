"""One-term prefix parser in exact M6 CI/CD/CB/CC source.
Imports the frozen QH1/stream1 gamma core unchanged.
"""
from pathlib import Path
import json,hashlib
import binary_parser_core as b
import quantified_q as qh
s=b.s;CI=b.CI;CD=b.CD;CB=b.CB;CC=b.CC;seq=b.seq
HERE=Path(__file__).parent

def term_parser():
 """Pre:r1..r7=0. Post:one term consumed, r5=valid, r8 preserved.
 r0 retains the unread tail on success, or0 on malformed input.
 """
 nop=b.clear(1)
 error=seq(b.clear(5),b.clear(7),b.clear(2))
 def read_bit(one,zero):
  return seq(b.pop_binary(),b.if_dec(0,seq(CI(0),b.if_dec(2,one,zero)),error))
 # Gamma's exact preconditions r1..r6=0 are restored before the call.
 variable=seq(b.clear(5),b.gamma_skip(),b.clear(4),b.if_dec(5,CI(5),b.clear(7)))
 two=seq(CI(7),CI(7))
 # First two tag bits distinguish0,var,S,binary; binary reads one more bit.
 body=read_bit(read_bit(read_bit(two,two),CI(7)),read_bit(variable,nop))
 return seq(CI(5),CI(7),b.loop_dec(7,body))

class BadTerm(Exception):pass

def reference(code):
 """Independent arithmetic prefix parser with a pending-term counter."""
 pending=1
 def read():
  nonlocal code
  digit=code%2;code//=2
  if code==0:raise BadTerm
  return digit
 try:
  while pending:
   pending-=1;a=read();c=read()
   if a==0 and c==0:pass
   elif a==0:
    k=0
    while read()==0:k+=1
    for _ in range(k):read()
   elif c==0:pending+=1
   else:read();pending+=2
  return code,1
 except BadTerm:return 0,0

def main():
 tree=term_parser();assert s.boundary(tree)==(0,0,False)
 program=(tree,b.CH);rows=s.sites(program);cfg,checks=s.graph_arithmetic(rows)
 assert cfg==s.graph_intervals(rows)
 def run(code):
  regs=[code,0,0,0,0,0,0,0,91];pc=0
  for steps in range(500*(code+1)+1):
   (op,*args),nexts=cfg[pc]
   if op=='halt':return regs,steps
   if op=='increment':regs[args[0]]+=1;pc=nexts[0]
   elif op=='decrement':
    r=args[0]
    if regs[r]:regs[r]-=1;pc=nexts[1]
    else:pc=nexts[0]
   else:pc=nexts[0]
  raise AssertionError(('Uniform bound exceeded',code))
 cases=0;successes=0;maxsteps=0;maxratio=0;grammar_cases=0
 for code in range(2049):
  tail,good=reference(code);final,steps=run(code)
  try:
   bits=qh.bits_from_code(code);reader=qh.Reader(bits);reader.term()
   expected=(qh.certificate_code(bits[reader.at:]),1)
  except qh.Invalid:expected=(0,0)
  assert (tail,good)==expected,(code,(tail,good),expected)
  grammar_cases+=1
  assert final==[tail,0,0,0,0,good,0,0,91],(code,final,(tail,good))
  assert steps<=500*(code+1)
  cases+=1;successes+=good;maxsteps=max(maxsteps,steps);maxratio=max(maxratio,steps/(code+1))
 # Deliberately nested/truncated examples within a bounded numeric size.
 samples=['00','0101','1000','1100000','1110000','110100000','01000100']
 for bits in samples:
  code=b.stack_code(bits);tail,good=reference(code);final,steps=run(code)
  try:
   bits=qh.bits_from_code(code);reader=qh.Reader(bits);reader.term()
   expected=(qh.certificate_code(bits[reader.at:]),1)
  except qh.Invalid:expected=(0,0)
  assert (tail,good)==expected,(code,(tail,good),expected)
  grammar_cases+=1
  assert final==[tail,0,0,0,0,good,0,0,91];cases+=1
 raw=(json.dumps(s.sites(tree),separators=(',',':'))+'\n').encode('ascii')
 (HERE/'term-parser.sites.json').write_bytes(raw)
 report={'status':'PASS_LOW_LEVEL_TERM_PARSER','cases':cases,'valid_prefixes_in_exhaustive_range':successes,
 'high_level_grammar_comparisons':grammar_cases,'exhaustive_numeric_range':[0,2048],'metrics':s.metrics(tree),'source_sha256':hashlib.sha256(raw).hexdigest(),
 'source_step_bound':'500*(input+1)','maximum_tested_steps':maxsteps,'maximum_tested_ratio':maxratio,
 'precondition':'r1..r7=0; r0 arbitrary natural; r8 arbitrary',
 'postcondition':'r0=unread tail andr5=1 on complete term; r0=r5=0 on malformed/truncated term; r1,r2,r3,r4,r6,r7=0; r8 unchanged',
 'dependency_sha256':hashlib.sha256((HERE/'binary_parser_core.py').read_bytes()).hexdigest(),
 'scope':'Exact closed M6 register source, independent CFGs and bounded differential checks. No physical allocation or kernel proof.'}
 (HERE/'term-parser-check.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
if __name__=='__main__':main()

