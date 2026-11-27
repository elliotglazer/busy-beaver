"""Reverse only implication's Cantor fields, including both fused AX and MP calls.
Formula/stack/input constructors otherwise retain their existing definitions.
"""
from pathlib import Path
import sys,json,hashlib,itertools
HERE=Path(__file__).parent;sys.path.insert(0,str(HERE.parent/'pa196-backend'))
import baseline as e
from experiment import local_cfg,run,cantor
core=e.mac['I'][1][0]
def rev(q):
 if e.s.leaf(q):return(q[0],{1:6,6:1}.get(q[1],q[1]))if q[0]in('CI','CD')else q
 return rev(q[0]),rev(q[1])
reverse_core=rev(core)
def replace_core(q):
 if q==core:return reverse_core
 if e.s.leaf(q):return q
 return replace_core(q[0]),replace_core(q[1])
newI=replace_core(e.mac['I'])

def main():
 base=HERE.parent/'pa196-backend/pa-round2-0-0-h5swap.json';tree=e.s.tree(json.loads(base.read_text()));word=e.flat(tree)
 tokens=e.tokenize(tree,50,131)+e.tokenize(tree,145,224)+e.tokenize(tree,291,4209)
 scopes=[(lo,hi)for k,lo,hi in tokens if k=='I']+[(264,291),(4284,4311)]
 assert all(word[lo:hi]==e.flat(e.mac['I'])for lo,hi in scopes)
 # Preserve every existing composition node and every primitive path.
 spans=[(lo+11,lo+21)for lo,hi in scopes]
 def patch(q,at=0):
  end=at+len(e.flat(q))
  if any(lo<=at and end<=hi for lo,hi in spans):return rev(q)
  if not any(at<hi and lo<end for lo,hi in spans):return q
  return patch(q[0],at),patch(q[1],at+len(e.flat(q[0])))
 new=patch(tree);rows=e.s.sites(new);oldrows=e.s.sites(tree);old=e.s.graph_intervals(oldrows);g=e.s.graph_intervals(rows)
 assert all(x[1]==y[1]for x,y in zip(old,g));assert[tuple(x[0:1])for x in rows]==[tuple(x[0:1])for x in oldrows]
 for i,(x,y)in enumerate(zip(rows,oldrows)):
  if not any(lo<=i<hi for lo,hi in spans):assert x==y
 cfg=local_cfg(newI);checks=0
 for a,b,w in itertools.product(range(7),repeat=3):
  r=[11,b,cantor(a,w),13,17,19,0,0,23];expected=list(r);expected[1]=4*cantor(b,a);expected[2]=w
  got,n=run(cfg,r);assert got==expected,(a,b,w,got,expected);checks+=1
 raw=e.s.compact(rows);(HERE/'implication-only-source.json').write_bytes(raw)
 r={'status':'SOURCE_ARITHMETIC_CANDIDATE','base_sha256':hashlib.sha256(base.read_bytes()).hexdigest(),'source_sha256':hashlib.sha256(raw).hexdigest(),'old_metrics':e.s.metrics(tree),'new_metrics':e.s.metrics(new),'logical_implication_instances':len(scopes)-1,'mp_implication_instances':1,'scopes':scopes,'new_constructor':'I(a,b)=4*Cantor.pair(b,a); Q/M/E, falsity1, defaulttheorem0, stack and command pairing unchanged','bounded_constructor_checks':checks,'scope':'All changed calls are precisely logical implication construction, including fusedrho8 outercall264-291 andMPcall4284-4311. Control destinations and all otherprimitive operands are unchanged. The arithmetic core is a register-permuted version of the existing pairing loop. Complete commands/calculus and literal runtime still require review; not a verified smaller machine.'}
 (HERE/'implication-only-result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items()if k!='scopes'},indent=2))
if __name__=='__main__':main()
