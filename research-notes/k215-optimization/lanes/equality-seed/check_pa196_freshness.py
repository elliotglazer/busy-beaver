"""Replay structural freshness paths under transposed PA-K constructors.
Each inequality rule is universal over naturals; this is not finite sampling.
"""
from pathlib import Path
import json,hashlib
H=Path(__file__).resolve().parent
raw=(H/'combined-certificate.json').read_bytes();r=json.loads(raw);ts=[]
for row in r['terms']:
 ts.append(tuple(row) if row[0] in ['zero','parameter'] else (row[0],*[ts[i] for i in row[1:]]))
def pos(t):
 if t[0] in ['R','Q','E','succ']:return True
 return t[0]=='I' and any(pos(x) for x in t[1:])
def path(o,i):
 if o==i:return []
 if o[0] not in ['I','R','Q','E','succ']:return None
 strict=o[0]!='I' or any(pos(x) for x in o[1:])
 for c in o[1:]:
  p=path(c,i)
  if p is not None:return [strict]+p
 return None
def neq(x,y,asm):
 if (x,y) in asm or (y,x) in asm:return True
 p=path(x,y)
 if p is not None and any(p):return True
 p=path(y,x)
 if p is not None and any(p):return True
 raise AssertionError(('unproved guard',x,y))
a,b,d=map(lambda x:('parameter',x),['a','b','d'])
counts={}
for name,root in r['outputs'].items():
 asm={(a,b)}
 if name in ['reverse_first_generic','reverse_second_generic']:asm.add((d,b))
 seen=set()
 def visit(i):
  if i in seen:return
  seen.add(i)
  for j in r['nodes'][i][2]:visit(j)
 visit(root);n=0
 for i in seen:
  rule,_,_,ids=r['nodes'][i]
  if rule=='SafeSeed':
   x,y,c=[ts[j] for j in ids]
   assert neq(c,x,asm) and neq(c,y,asm);n+=2
  elif rule in ['MatrixVac','EqVac','RelVac','Seed','KSeed']:raise AssertionError(('unexpanded interface',rule))
 counts[name]=n
try:neq(a,a,set())
except AssertionError:pass
else:raise AssertionError('identical labels accepted')
result={'status':'pass','source_certificate_sha256':hashlib.sha256(raw).hexdigest(),'guards_checked_by_output':counts,
 'numeric_constructors':{'I':'4*pair(x,y)','R':'4*pair(y,x)+1','Q':'4*pair(body,binder)+2','E':'4*pair(x,y)+3'},
 'arithmetic_basis':['pair(x,y)>=x and >=y','positive tagged constructors strictly dominate both fields regardless of field order','I dominates both fields and is strict if either input is positive','successor is strict'],
 'decoded_matrix_freshness':'For n>0, each field of decode(n/4) is <=n/4<n. Induction gives all labels of dec(n) < n. At n=0, the PA decoder returns truth and has no labels.',
 'negative_control':'identical-label strict guard rejected','scope':'Universal arithmetic bound paths for every SafeSeed leaf of the stored schematic reverse proof. The inequality basis and full decoder induction remain to be implemented in the proof assistant.'}
(H/'pa196-freshness-result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
