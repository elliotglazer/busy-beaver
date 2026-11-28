"""Combine compatible replacements, check affected full original cases, minimize the literal total table."""
from pathlib import Path
import sys,itertools
here=Path(__file__).resolve().parent
head=(here/'universal.py').read_text().split("remembered=[];input_name=",1)[0]
env={'__file__':str(here/'universal.py')};exec(compile(head,'universal.py','exec'),env)
env['remembered']=[]
original=env['original'];verify=env['verify'];json=env['json'];hashlib=env['hashlib']
def quotient(src):
 reach=[74];seen={74}
 for q in reach:
  for b in (0,1):
   t=src[q,b][2]
   if t!=254 and t not in seen:seen.add(t);reach.append(t)
 group={q:0 for q in reach};group[254]=-1
 while True:
  keys={};new={254:-1}
  for q in reach:
   sig=tuple((w,d,group[t])for b in (0,1)for w,d,t in [src[q,b]])
   if sig not in keys:keys[sig]=len(keys)
   new[q]=keys[sig]
  if new==group:break
  group=new
 records={};
 for q in reach:
  i=group[q];row=tuple((w,'R'if d==1 else'L',group[t])for b in(0,1)for w,d,t in[src[q,b]])
  if i in records:assert records[i]==row
  else:records[i]=row
 order=[group[74]];num={order[0]:0}
 for i in order:
  for w,d,t in records[i]:
   if t>=0 and t not in num:num[t]=len(order);order.append(t)
 n=len(order);num[-1]=n
 machine=''.join(f'{num[i]} {b} {w} {d} {num[t]}\n'for i in order for b,(w,d,t)in enumerate(records[i]))
 return n,machine,{q:num[group[q]]for q in group}
options=json.loads((here/'universal-empirical.json').read_bytes())['successes']
best=244;receipt=[];results=[]
for length in range(1,len(options)+1):
 for seq in itertools.combinations(options,length):
  edits={};ok=True
  for a,b,x,y,_ in seq:
   for q in (a,b):
    for i,r in enumerate((x,y)):
     if (q,i)in edits and edits[q,i]!=tuple(r):ok=False
     edits[q,i]=tuple(r)
  if not ok:continue
  res,err=verify(edits)
  if res is None:continue
  src=original|edits;n,txt,m=quotient(src)
  d=dict(states=n,choices=[x[:4]for x in seq],effective_edits=[[q,b,*r]for(q,b),r in sorted(edits.items())if r!=original[q,b]],verified=res,
   table_sha256=hashlib.sha256(txt.encode()).hexdigest(),native_to_dense=m)
  results.append({'states':n,'n_edits':len(d['effective_edits']),'hash':d['table_sha256']})
  if n<best:
   best=n;receipt=d
   (here/'champion.tm').write_bytes(txt.encode());(here/'champion.json').write_bytes((json.dumps(d,indent=2)+'\n').encode())
   print(n,d['table_sha256'],d['effective_edits'],flush=True)
(here/'combined-results.json').write_bytes((json.dumps(results,indent=2)+'\n').encode())
