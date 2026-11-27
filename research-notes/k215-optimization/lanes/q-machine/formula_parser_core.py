"""Closed M6 formula-boundary parser for frozen QH1/stream1 syntax.
The input, output, and caller-context convention preserve the earlier ABI.
The frozen gamma/term sources are imported read-only, never edited.
"""
from pathlib import Path
import json,hashlib
import binary_parser_core as b
import quantified_q as qh
s=b.s;CI=b.CI;CD=b.CD;CB=b.CB;CC=b.CC;seq=b.seq
HERE=Path(__file__).parent

def gamma_without_count():
 """Erase write-only pop counting, freeing r4 for a caller counter."""
 pattern=(b.pop_binary(),CI(4));removed=0
 def transform(t):
  nonlocal removed
  if t==pattern:removed+=1;return b.pop_binary()
  if s.leaf(t):return t
  return transform(t[0]),transform(t[1])
 result=transform(b.gamma_skip());assert removed==2
 assert all(not(op in ('CI','CD')and arg==4)for _,op,arg in s.sites(result))
 return result

def term_preserving_formula_count():
 """Term parser variant preserving r4 and r8, with no consumed-count output."""
 nop=b.clear(1)
 error=seq(b.clear(5),b.clear(7),b.clear(2))
 def read_bit(one,zero):
  return seq(b.pop_binary(),b.if_dec(0,seq(CI(0),b.if_dec(2,one,zero)),error))
 variable=seq(b.clear(5),gamma_without_count(),b.if_dec(5,CI(5),b.clear(7)))
 two=seq(CI(7),CI(7))
 body=read_bit(read_bit(read_bit(two,two),CI(7)),read_bit(variable,nop))
 return seq(CI(5),CI(7),b.loop_dec(7,body))

def formula_parser():
 """Pre:r1..r7=0; r8 arbitrary. Return exact formula suffix and validity.
 r4 is pending formulas, r7 pending terms; r8 is preserved caller context.
 """
 nop=b.clear(1)
 error=seq(b.clear(5),b.clear(4),b.clear(2))
 def read_bit(one,zero):
  return seq(b.pop_binary(),b.if_dec(0,seq(CI(0),b.if_dec(2,one,zero)),error))
 term=term_preserving_formula_count()
 def parse_term_then(after):
  return seq(b.clear(5),term,b.if_dec(5,seq(CI(5),after),b.clear(4)))
 equality=parse_term_then(parse_term_then(nop))
 # F00,Eq01,Imp10,All11. Binders are syntactically unary, not discarded.
 body=read_bit(read_bit(CI(4),seq(CI(4),CI(4))),read_bit(equality,nop))
 return seq(CI(5),CI(4),b.loop_dec(4,body))

def graph(tree):
 rows=s.sites((tree,b.CH));cfg,_=s.graph_arithmetic(rows);assert cfg==s.graph_intervals(rows)
 return rows,cfg

def runner(tree):
 rows,cfg=graph(tree)
 def run(initial,limit):
  regs=list(initial);pc=0
  for steps in range(limit+1):
   (op,*args),nexts=cfg[pc]
   if op=='halt':return regs,steps
   if op=='increment':regs[args[0]]+=1;pc=nexts[0]
   elif op=='decrement':
    r=args[0]
    if regs[r]:regs[r]-=1;pc=nexts[1]
    else:pc=nexts[0]
   else:pc=nexts[0]
  raise AssertionError(('Execution bound exceeded',initial,limit))
 return run

def check_count_erasure():
 oldrows,oldcfg=graph(b.gamma_skip());newrows,newcfg=graph(gamma_without_count())
 erased={i for i,(_,op,arg)in enumerate(oldrows)if(op,arg)==('CI',4)}
 keep=[i for i in range(len(oldrows))if i not in erased];mapping={old:new for new,old in enumerate(keep)}
 assert [oldrows[i][1:]for i in keep]==[r[1:]for r in newrows]
 def target(i):
  while i in erased:i=oldcfg[i][1][0]
  return mapping[i]
 for new,old in enumerate(keep):
  assert oldcfg[old][0]==newcfg[new][0]
  assert [target(i)for i in oldcfg[old][1]]==newcfg[new][1]
 return len(erased)

def main():
 removed=check_count_erasure()
 termrun=runner(term_preserving_formula_count());term_cases=0
 import term_parser_core as previous
 for code in range(257):
  tail,good=previous.reference(code)
  final,steps=termrun([code,0,0,0,31,0,0,0,91],500*(code+1))
  assert final==[tail,0,0,0,31,good,0,0,91]
  term_cases+=1
 tree=formula_parser();assert s.boundary(tree)==(0,0,False)
 run=runner(tree);cases=0;successes=0;maxsteps=0;maxratio=0
 samples=[]
 for formula in [('a',('e',('v',0),('v',0))),
                 ('a',('a',('e',('v',1),('v',0)))),
                 ('i',('f',),('a',('e',('v',0),('v',0)))),
                 ('e',('p',('z',),('z',)),('m',('z',),('z',)))]:
  bits=qh.formula_bits(formula)
  samples.extend([qh.certificate_code(bits),qh.certificate_code(bits+'10'),
                  qh.certificate_code(bits[:-1])])
 for code in list(range(4097))+samples:
  try:
   bits=qh.bits_from_code(code);reader=qh.Reader(bits);reader.formula()
   tail,good=qh.certificate_code(bits[reader.at:]),1
  except qh.Invalid:tail,good=0,0
  final,steps=run([code,0,0,0,0,0,0,0,91],2500*(code+1))
  assert final==[tail,0,0,0,0,good,0,0,91],(code,final,(tail,good))
  assert steps<=2500*(code+1)
  cases+=1;successes+=good;maxsteps=max(maxsteps,steps);maxratio=max(maxratio,steps/(code+1))
 raw=(json.dumps(s.sites(tree),separators=(',',':'))+'\n').encode('ascii')
 (HERE/'formula-parser.sites.json').write_bytes(raw)
 report={'status':'PASS_LOW_LEVEL_FORMULA_PARSER','formula_cases':cases,'term_context_preservation_cases':term_cases,
 'targeted_binder_equality_suffix_cases':len(samples),
 'valid_formula_prefixes':successes,'exhaustive_numeric_range':[0,4096],
 'metrics':s.metrics(tree),'source_sha256':hashlib.sha256(raw).hexdigest(),
 'source_step_bound':'2500*(input+1)','maximum_tested_steps':maxsteps,'maximum_tested_ratio':maxratio,
 'write_only_gamma_counter_steps_erased':removed,'erasure_cfg_projection_checked':True,
 'precondition':'r1..r7=0; r0 arbitrary natural; r8 arbitrary caller context',
 'postcondition':'r0 exact unread suffix,r5=1 on success; r0=r5=0 on malformed/truncated formula; r1,r2,r3,r4,r6,r7=0; r8 unchanged',
 'open_formulas':'Variable indices are unrestricted. All is a syntactic binder; this core neither instantiates formulas nor tests closedness.',
 'scope':'Actual closed M6 source and exact grammar differential tests. No physical allocation, state count, or kernel theorem.'}
 (HERE/'formula-parser-check.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
if __name__=='__main__':main()
