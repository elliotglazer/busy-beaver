"""Complete symbolic source-contract check for the fixed 206-state candidate.
Runs every primitive, both decrement branches, arbitrary natural gap/file.
Uses the already source-reviewed M6.Runtime segment rules; no concrete sampling.
"""
from pathlib import Path
from types import SimpleNamespace
import re,json,time,hashlib,sys
R=Path(__file__).resolve().parent
ns={'__file__':str(R/'source_restricted_fold.py')};exec(compile((R/'source_restricted_fold.py').read_text().split('trials=[];folds=[];start=time.monotonic()')[0],'source','exec'),ns)
base=ns['base'];paths=ns['paths'];nodes=ns['nodes'];read=ns['read']
lit=(R/'baseline/ProofSources/M207/Literal.lean').read_text();forward=json.loads(re.search(r'def forwardTable : List Nat := (\[[^\n]+\])',lit)[1]);inverse=json.loads(re.search(r'def inverseTable : List Nat := (\[[^\n]+\])',lit)[1]);assert all(forward[inverse[q]]==q for q in range(210))
oldlabels=[q for q in range(210)if q not in{126,178}];old_dense={q:i for i,q in enumerate(oldlabels)}
native=lambda q:inverse[old_dense[q]]
names={int(k):v for k,v in json.loads((R/'contextual-fold-receipt.json').read_text())['native_to_dense'].items()};inv={v:k for k,v in names.items()};candidate=base
T={(native(q),b):(w,d,native(t))for(q,b),(w,d,t)in candidate.items()}
# Import only the reviewed symbolic executor, substituting its table provider.
rtpath=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/formula-encoding/pa196-backend/runtime_footprint.py');rt={'b':SimpleNamespace(T=T)}
code=rtpath.read_text().split('def decode_prefix')[0].replace('import baseline as b','')
exec(compile(code,str(rtpath),'exec'),rt)
BIT,RUN,BOX,NONE,step,norm,normL=[rt[x]for x in('BIT','RUN','BOX','NONE','step','norm','normL')]
physical=[6,2,0,4,3,7,8,5,1];ENTRY=native(74);HALT=native(209)
def locate(p):
 n=196;i=0
 for j,b in enumerate(p):
  t=nodes[n]
  if isinstance(t,str):assert set(p[j:])<={'0'};return i
  l,r,_=t
  if b=='0':n=l
  else:i+=1 if isinstance(nodes[l],str)else nodes[l][2];n=r
 return i
def succ(p):
 x=int(p,2)+1
 assert x<2**len(p)
 return f'{x:0{len(p)}b}'
def cut(p,edge,count):
 i=len(p)
 while count:
  i-=1;assert i>=0
  if p[i]==edge:count-=1
 return p[:i]
def after(p):return locate(succ(p))
def opdecode(raw):
 if raw=='.halt':return 'halt',0
 m=re.fullmatch(r'\(\.(inc|dec|breakTo|continueTo) (\d+)\)',raw);assert m,raw
 return m[1],int(m[2])
start=time.monotonic();fail=[];checked=0;maxsteps=0;interior=[];observed=set();changed_row_count=0
for i,(path,raw)in enumerate(paths):
 op,arg=opdecode(raw)
 for branch in([True,False]if op=='dec'else[None]):
  br=(physical[arg],branch)if branch is not None else None
  eff=('inc',physical[arg])if op=='inc'else('dec',physical[arg])if op=='dec'and branch is False else('none',)
  extra=1 if op=='dec'and branch is False else 0
  if op=='inc':dest=after(path)
  elif op=='dec':dest=after(cut(path,'0',1))if branch else after(path)
  elif op=='breakTo':dest=after(cut(path,'0',arg))
  elif op=='continueTo':dest=locate(cut(path,'1',arg))
  else:dest=None
  target=None if dest is None else norm(tuple(BIT(int(x))for x in paths[dest][0])+(RUN(0,1,48+extra-len(paths[dest][0])),BIT(1),BOX(('plain',eff))))
  state=(ENTRY,False,(BIT(1),),tuple(BIT(int(x))for x in path)+(RUN(0,1,48-len(path)),BIT(1),BOX(NONE)))
  moved=False;prev_entry=False;entries=0
  try:
   for tick in range(3000):
    if moved and op=='halt'and state[0]==HALT:break
    if moved and state[:2]==(ENTRY,False)and normL(state[2])==normL((BIT(1),))and norm(state[3])==target:break
    if state[0]==ENTRY and not prev_entry:
     entries+=1
     if moved:interior.append({'site':i,'branch':branch,'tick':tick,'state':state})
    prev_entry=state[0]==ENTRY
    used=[];state,m=step(state,br,used);observed.update(used);moved|=m
   else:raise ValueError(('fuel',i,op,branch))
   checked+=1;maxsteps=max(maxsteps,tick)
  except Exception as ex:
   fail.append({'site':i,'path':path,'op':op,'branch':branch,'error':repr(ex)})
   if len(fail)>=10:break
 if fail:break
report={'status':'PASS'if not fail else'FAIL','cases_checked':checked,'expected_cases':sum(2 if opdecode(raw)[0]=='dec'else 1 for p,raw in paths),'max_symbolic_steps':maxsteps,'interior_entry_count':len(interior),'interior_entry_sites':sorted({x['site']for x in interior}),'failures':fail,'seconds':time.monotonic()-start,'entry_native':ENTRY,'halt_native':HALT,'executor_sha256':hashlib.sha256(rtpath.read_bytes()).hexdigest(),'baseline_sha256':hashlib.sha256((R/'baseline/data/zf207.tm').read_bytes()).hexdigest(),'read_rows_count':len(observed)}
(R/'baseline-full-runtime.json').write_text(json.dumps(report,indent=2)+'\n');(R/'baseline-interior-entries.json').write_text(json.dumps(interior,separators=(',',':'))+'\n');print(json.dumps({k:v for k,v in report.items()if k!='interior_entry_sites'}))

