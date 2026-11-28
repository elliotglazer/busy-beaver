from pathlib import Path
import sys
L=Path(sys.argv.pop(1))
original=L/'integration/allocate_pa196_immutable.py'
src=original.read_text()
needle=" domains={n:set(pool)for n in newnodes};reqs={}"
assert src.count(needle)==1
src=src.replace(needle," defaults[(('CI',6),1)]=(1,1,13)\n leafacts[(('CI',6),1)][(1,1,13)]+=1\n"+needle)
start=" assignments=dfs({n:set(v)for n,v in domains.items()})"
assert src.count(start)==1
new=""" assignments={}
 taken=set()
 def assign(n,q):
  if n in assignments:
   assert assignments[n]==q
   return
  assert q in domains[n] and q not in taken
  assignments[n]=q; taken.add(q)
  for ch,t in reqs[n,q]:assign(ch,t)
 for n,vs in domains.items():
  if len(vs)==1:assign(n,next(iter(vs)))
 for n in newnodes:
  if n in assignments: continue
  q=next(q for q in sorted(domains[n]) if q>=500 and q not in taken)
  assign(n,q)
"""
src=src.replace(start,new)
exec(compile(src,str(original),'exec'),{'__file__':str(original),'__name__':'__main__'})

