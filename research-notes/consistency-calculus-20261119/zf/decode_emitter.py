"""Recover candidate postfix emitter boundaries from the pinned source tree.
This is syntax intake, not yet a semantic calibration of the macro names.
"""
from pathlib import Path
from functools import lru_cache
import json
R=Path(__file__).resolve().parent
ns={'__file__':str(R/'source_rotations.py')}
exec(compile((R/'source_rotations.py').read_text().split('parents=defaultdict(list)')[0],'setup','exec'),ns)
s=ns['s'];nodes=ns['nodes']
@lru_cache(None)
def n(i):
 x=nodes[i]
 if isinstance(x,str):
  for p,raw in ns['paths']:
   if raw==x:return s.subtree(ns['tree'],p)
 return n(x[0]),n(x[1])
@lru_cache(None)
def flat(t):return (t,)if s.leaf(t)else flat(t[0])+flat(t[1])
mac={k:n(i)for k,i in {'a':74,'b':81,'c':99,'I':87,'Z':49,'+':58}.items()}
for k in 'abc':mac['L'+k]=mac[k][1]
patterns=sorted([(flat(v),k)for k,v in mac.items()],key=lambda p:-len(p[0]))
word=flat(n(196));spans={}
for i in range(90,184):
 w=flat(n(i));at=0;out=[]
 while at<len(w):
  for pat,k in patterns:
   if w[at:at+len(pat)]==pat:out.append(k);at+=len(pat);break
  else:break
 if at==len(w):spans[i]=' '.join(out)
report={'scope':'Macro names provisional until source contracts read','macro_nodes':{'a':74,'b':81,'c':99,'I':87,'Z':49,'+':58},'fully_tokenized_nodes':spans}
(R/'emitter-syntax-intake.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
