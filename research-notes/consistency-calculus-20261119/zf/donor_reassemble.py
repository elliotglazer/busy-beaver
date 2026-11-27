"""Reassemble closed source factors through hash-consed pure decoder pairs.
This preserves the primitive word and checks both independent CFG resolvers.
Physical source primitives and startup remain separate acceptance gates.
"""
from pathlib import Path
from collections import Counter
from functools import lru_cache
import json,random,time,hashlib
R=Path(__file__).resolve().parent
ns={'__file__':str(R/'source_rotations.py')}
exec(compile((R/'source_rotations.py').read_text().split('parents=defaultdict(list)')[0],'setup','exec'),ns)
base,groups,tree,s=ns['base'],ns['groups'],ns['tree'],ns['s']
@lru_cache(None)
def size(n):return 1 if s.leaf(n)else size(n[0])+size(n[1])
@lru_cache(None)
def shape(n):
 if s.leaf(n):return 0,0,0
 a,b=shape(n[0]),shape(n[1]);return a[0]+1,max(a[0]+1,a[1],b[1]),max(a[2],b[2])+1
pure={q for q,b in base if b==0 and all(base[q,b][:2]==(b,1)for b in(0,1))}
roots=[q for q,ns1 in groups.items()if len(ns1)==1 and q in pure and s.boundary(next(iter(ns1)))==(0,0,False)and size(next(iter(ns1)))>=50]
prefixes=ns['prefixes'];oldword=[r[1:]for r in s.sites(tree)];oldcfg=s.graph_intervals(s.sites(tree))
def split(n,q,threshold):
 if size(n)<=threshold or q not in pure or s.leaf(n)or any(s.boundary(c)!=(0,0,False)for c in n):return [(n,q)]
 return split(n[0],base[q,0][2],threshold)+split(n[1],base[q,1][2],threshold)
def trim(T):
 seen=set();agenda=[0]
 while agenda:
  q=agenda.pop()
  if q==209 or q in seen:continue
  seen.add(q);agenda.extend(T[q,b][2]for b in(0,1))
 return {k:v for k,v in T.items()if k[0]in seen}
rng=random.Random(200206);start=time.monotonic();records=[];found=[];best=207
for root in sorted(roots,key=lambda q:-size(next(iter(groups[q])))):
 node=next(iter(groups[root]))
 for threshold in(1,4,8,16,26,40,80):
  atoms=split(node,root,threshold)
  if len(atoms)<3:continue
  for rep in range(12):
   T=dict(base);rev={(base[q,0][2],base[q,1][2]):q for q in pure if q!=root};fresh=500
   seq=list(atoms)
   while len(seq)>1:
    freq=Counter((seq[i][1],seq[i+1][1])for i in range(len(seq)-1));opts=[]
    for i in range(len(seq)-1):
     a,b=seq[i],seq[i+1];pair=(a[1],b[1]);sh=shape((a[0],b[0]))
     if sh[1]>7 or sh[2]>44:continue
     reuse=int(pair in rev);score=(reuse*2+freq[pair]-1,-sh[2],rng.random())
     opts.append((score,pair))
    if not opts:break
    pair=max(opts)[1]
    if pair not in rev:
     rev[pair]=fresh;T[fresh,0]=(0,1,pair[0]);T[fresh,1]=(1,1,pair[1]);fresh+=1
    q=rev[pair];out=[];i=0
    while i<len(seq):
     if i+1<len(seq)and(seq[i][1],seq[i+1][1])==pair:
      out.append(((seq[i][0],seq[i+1][0]),q));i+=2
     else:out.append(seq[i]);i+=1
    seq=out
   if len(seq)!=1:continue
   newnode,entry=seq[0]
   T={(q,b):(w,d,entry if t==root else t)for(q,b),(w,d,t)in T.items()if q!=root};T=trim(T);count=len(T)//2
   record={'root':root,'threshold':threshold,'rep':rep,'atoms':len(atoms),'states':count};records.append(record)
   if count<best:best=count;print(json.dumps({'best':record}),flush=True)
   if count<=206:
    newtree=tree
    for path in sorted(prefixes[root],key=len,reverse=True):newtree=s.replace(newtree,path,newnode)
    newrows=s.sites(newtree)
    assert [r[1:]for r in newrows]==oldword
    assert s.graph_intervals(newrows)==oldcfg==s.graph_arithmetic(newrows)[0]
    names={q:i for i,q in enumerate(sorted({q for q,b in T}))};names[209]=len(names)
    ident=f'donor-{len(found)}';tp=R/(ident+'.tm');sp=R/(ident+'.sites.json')
    tp.write_text(''.join(f'{names[q]} {b} {w} {"R"if d==1 else"L"} {names[t]}\n'for(q,b),(w,d,t)in sorted(T.items())));sp.write_bytes(s.compact(newrows))
    found.append(dict(record,id=ident,native_to_dense=names,entry_native=74,source_metrics=s.metrics(newtree),table_sha256=hashlib.sha256(tp.read_bytes()).hexdigest(),source_sha256=hashlib.sha256(sp.read_bytes()).hexdigest()))
    if len(found)>=3:break
   if time.monotonic()-start>100:break
  if len(found)>=3 or time.monotonic()-start>100:break
 if len(found)>=3 or time.monotonic()-start>100:break
report={'scope':'Exact word/CFG synthesis only, runtime and startup unverified','seconds':time.monotonic()-start,'trials':len(records),'best_states':best,'found':found,'records':records}
(R/'donor-reassembly-receipt.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items()if k!='records'}))
