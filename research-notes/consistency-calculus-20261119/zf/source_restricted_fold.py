"""Source-language-restricted decoder fold search; bounded and fail closed."""
from pathlib import Path
from collections import defaultdict
import re,json,time,hashlib
ROOT=Path(__file__).resolve().parent
ENTRY=74;HALT=209;OMITTED={126,178}
def read(p):return {(int(q),int(b)):(int(w),1 if d=='R' else -1,int(t))for q,b,w,d,t in(l.split()for l in p.read_text().splitlines()if l.strip())}
old=read(ROOT/'baseline/data/zf209.tm');dense=read(ROOT/'baseline/data/zf207.tm');labels=[q for q in range(210)if q not in OMITTED]
base={(labels[q],b):(w,d,labels[t])for(q,b),(w,d,t)in dense.items()}
seen=set();todo=[0]
while todo:
 q=todo.pop()
 if q in(ENTRY,HALT)or q in seen:continue
 seen.add(q);todo.extend(old[q,b][2]for b in(0,1))
region={q for q in range(209)if q not in seen and all(old[q,b][2]!=q for b in(0,1))}-OMITTED
nodes={}
for line in(ROOT/'baseline/ProofSources/M207/SourceTreeData.lean').read_text().splitlines():
 m=re.fullmatch(r'def node(\d+) : Tree := \.node (\d+) node(\d+) node(\d+)',line)
 if m:
  i,n,l,r=map(int,m.groups());nodes[i]=(l,r,n);continue
 m=re.fullmatch(r'def node(\d+) : Tree := \.leaf (.*)',line)
 if m:nodes[int(m[1])]=m[2]
paths=[]
def expand(i,p=''):
 t=nodes[i]
 if isinstance(t,str):paths.append((p,t));return 1
 l,r,n=t;a=expand(l,p+'0');b=expand(r,p+'1');assert a+b==n;return n
assert expand(196)==4341
cases=[];used=defaultdict(set);foot=defaultdict(set)
for p,op in paths:
 tape={i:0 for i in range(-1,49)};tape[-1]=1;tape[48]=1
 for i,b in enumerate(p):tape[i]=int(b)
 ini=tape.copy();q=ENTRY;h=0
 for n in range(1,101):
  assert h in tape,(p,q,h)
  b=tape[h];used[q].add(b);foot[q].add(h);w,d,q=base[q,b];tape[h]=w;h+=d
  if q not in region:break
 else:raise AssertionError('decoder timeout')
 cases.append((ini,q,h,tape,p,op,n))
# The generated source uses the decoder during blank initialization too.
# Add every actual decoder entrance before the first complete source frame.
startup_entries=[];sq=sh=0;stape=set()
for sn in range(58616):
 if sq==ENTRY:
  ini={i:int(sh+i in stape) for i in range(-1,49)}
  assert ini[-1]==1
  tape=ini.copy();q=ENTRY;h=0
  for n in range(1,101):
   assert h in tape
   b=tape[h];used[q].add(b);foot[q].add(h);w,d,q=base[q,b];tape[h]=w;h+=d
   if q not in region:break
  else:raise AssertionError('startup decoder timeout')
  cases.append((ini,q,h,tape,'startup-'+str(sn),'startup',n))
  startup_entries.append(sn)
 b=int(sh in stape);w,d,sq=base[sq,b]
 if w:stape.add(sh)
 else:stape.discard(sh)
 sh+=d
assert sq==ENTRY
# Deduplicate semantic decoder inputs by the first 49 cells.
seen_inputs={}
for c in cases:seen_inputs[tuple(c[0].values())]=c
cases=list(seen_inputs.values())
def check(tab,limit=120):
 for i,(ini,eq,eh,out,p,op,_)in enumerate(cases):
  tape=ini.copy();q=ENTRY;h=0
  for n in range(limit):
   if h not in tape or(q,tape[h])not in tab:return False,i,n
   w,d,q=tab[q,tape[h]];tape[h]=w;h+=d
   if(q,h)==(eq,eh)and tape==out:break
  else:return False,i,limit
 return True,len(cases),n
assert check(base)[0]
trials=[];folds=[];start=time.monotonic()
for q in sorted(region-{ENTRY}):
 for p in sorted(region-{ENTRY,q}):
  remap=lambda z:p if z==q else z
  rows={}
  for b in(0,1):
   actions={(w,d,remap(t))for s in(q,p)if b in used.get(s,())for w,d,t in[base[s,b]]}
   if len(actions)>1:break
   rows[b]=next(iter(actions))if actions else (base[p,b][0],base[p,b][1],remap(base[p,b][2]))
  else:
   tab={(s,b):(w,d,remap(t))for(s,b),(w,d,t)in base.items()if s!=q}
   for b in(0,1):tab[p,b]=rows[b]
   ok,where,n=check(tab);trials.append(dict(remove=q,retain=p,passed=ok,case=where,steps=n))
   if ok:folds.append((q,p,tab));break
  if time.monotonic()-start>90:break
 if folds or time.monotonic()-start>90:break
result=dict(source_paths=len(paths),startup_entries=len(startup_entries),distinct_frames=len(cases),decoder_states_observed=len(used),max_path=max(map(lambda x:len(x[0]),paths)),max_decoder_steps=max(c[-1]for c in cases),footprint=[min(min(v)for v in foot.values()),max(max(v)for v in foot.values())],single_bit={str(q):sorted(v)for q,v in used.items()if len(v)==1},unvisited=sorted(region-set(used)),trials=trials,folds=[(q,p)for q,p,t in folds],seconds=time.monotonic()-start)
(ROOT/'source-restricted-receipt.json').write_text(json.dumps(result,indent=2)+'\n')
if folds:
 q,p,t=folds[0];states=sorted({s for s,b in t});names={s:i for i,s in enumerate(states)};names[209]=len(states)
 target=ROOT/'source-restricted206.tm';target.write_text(''.join(f'{names[s]} {b} {w} {"R"if d==1 else"L"} {names[z]}\n'for(s,b),(w,d,z)in sorted(t.items())))
 result['sha256']=hashlib.sha256(target.read_bytes()).hexdigest()
print(json.dumps(result))

