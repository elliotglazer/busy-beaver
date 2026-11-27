"""Lossless-identity decoder patching for local head permutations.
The compiler leaves exact old subtree entries untouched. Changed sole-incoming
pure ancestors can be overwritten if their old source role is not reused.
All candidate correctness remains subject to full primitive/startup validation.
"""
from pathlib import Path
from collections import Counter
import json,time,hashlib,random,itertools
R=Path(__file__).resolve().parent
ns={'__file__':str(R/'permute_emitter.py')}
exec(compile((R/'permute_emitter.py').read_text().split('randomgen=random.Random')[0],'setup','exec'),ns)
base,groups,tree,s,sp,oldstates,leafacts,pure,headtrees,headranges,bind=[ns[x]for x in('base','groups','tree','s','sp','oldstates','leafacts','pure','headtrees','headranges','bind')]
indeg=Counter(t for w,d,t in base.values())
def compile_patch(new):
 newnodes=sp.nodes(new);T=dict(base);fresh=500;memo={};changed=set()
 def alloc(n):
  nonlocal fresh
  if n in memo:return memo[n]
  if n in oldstates:
   options=oldstates[n]-changed
   if options:q=min(options);memo[n]=q;return q
  assert not s.leaf(n)
  edges=tuple(leafacts[c,b].most_common(1)[0][0]if s.leaf(c)else(b,1,alloc(c))for b,c in enumerate(n))
  options=[q for q,b in T if b==0 and q not in changed and (T[q,0],T[q,1])==edges]
  if options:q=min(options)
  else:q=fresh;fresh+=1;T[q,0],T[q,1]=edges
  memo[n]=q;return q
 def patch(newn,oldn,q):
  if newn==oldn:return q
  if q not in pure or indeg[q]!=1 or oldn in newnodes or len(groups[q])!=1:return alloc(newn)
  changed.add(q)
  for b,c in enumerate(newn):
   oc=oldn[b]
   if c==oc:continue
   if s.leaf(c):T[q,b]=leafacts[c,b].most_common(1)[0][0]
   elif s.leaf(oc):T[q,b]=(b,1,alloc(c))
   else:T[q,b]=(b,1,patch(c,oc,base[q,b][2]))
  memo[newn]=q;return q
 target=175;p='10101001010';q=patch(s.subtree(new,p),s.subtree(tree,p),target)
 if q!=target:
  T={(z,b):(w,d,q if t==target else t)for(z,b),(w,d,t)in T.items()}
 seen=set();agenda=[0]
 while agenda:
  z=agenda.pop()
  if z==209 or z in seen:continue
  seen.add(z);agenda.extend(T[z,b][2]for b in(0,1))
 return {k:v for k,v in T.items()if k[0]in seen},sorted(changed)
identity,_=compile_patch(tree);assert identity==base
rng=random.Random(191206);records=[];found=[];began=time.monotonic();best=207
for width in(2,3,4,5,6):
 for first in range(7-width):
  last=first+width;lo,hi=bind[headranges[first][0]][1],bind[headranges[last-1][1]][1]
  perms=list(itertools.permutations(range(first,last)));rng.shuffle(perms)
  for order in perms:
   if order==tuple(range(first,last)):continue
   word=sum((ns['flat'](headtrees[i])for i in order),())
   variants=[sp.serial([headtrees[i]for i in order])]
   atoms=ns['segment'](word)
   if atoms:
    for _ in range(3):
     n=ns['join'](atoms,rng)
     if n is not None:variants.append(n)
   for replacement in variants:
    new=sp.apply_closed_splices(tree,{(lo,hi):replacement});T,changes=compile_patch(new);count=len(T)//2
    record={'head_interval':[first,last],'order':order,'states':count,'patched_states':changes};records.append(record)
    if count<best:best=count;print(json.dumps({'best':record}),flush=True)
    if count<=206:
     rows=s.sites(new);assert s.graph_arithmetic(rows)[0]==s.graph_intervals(rows)
     ident=f'local-swap-{len(found)}';names={q:i for i,q in enumerate(sorted({q for q,b in T}))};names[209]=len(names)
     tp=R/(ident+'.tm');fp=R/(ident+'.sites.json')
     tp.write_text(''.join(f'{names[q]} {b} {w} {"R"if d==1 else"L"} {names[t]}\n'for(q,b),(w,d,t)in sorted(T.items())));fp.write_bytes(s.compact(rows))
     found.append(dict(record,id=ident,native_to_dense=names,table_sha256=hashlib.sha256(tp.read_bytes()).hexdigest(),source_sha256=hashlib.sha256(fp.read_bytes()).hexdigest()))
     if len(found)>=3:break
   if len(found)>=3 or time.monotonic()-began>105:break
  if len(found)>=3 or time.monotonic()-began>105:break
 if len(found)>=3 or time.monotonic()-began>105:break
report={'scope':'Synthesis only, full runtime/startup pending','identity_table_exact':True,'identity_states':207,'trials':len(records),'seconds':time.monotonic()-began,'best_states':best,'found':found,'records':records}
(R/'local-head-swap-receipt.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items()if k!='records'}))
