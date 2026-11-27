"""Focused all-symbolic finite-window context extraction and bounded local merge test."""
from pathlib import Path
import sys,json,hashlib,time
P=Path(__file__).parent;sys.path[:0]=[str(P.parent/'integration'),str(P.parent/'formula-encoding/pa196-backend')]
import check_pa_candidate as ck
rt=ck.rt;e=ck.pa
D=P.parent/'integration/pa-partial-fold-213-1338';table=D/'candidate.native.tm';source=P.parent/'emitter-sharing/pa-two-rotation-2.json'
T=e.b.read_table(table.read_bytes().replace(b'#! start 74\n',b'#! start 0\n',1))
pairs=[(20,137),(26,28),(26,179),(30,301),(31,128),(1333,1342)]
selected={q for pair in pairs for q in pair};contexts={q:set()for q in selected};W=6

def expand(xs):
 out=[]
 for x in xs:
  if x[0]=='b':out.append(x[1])
  elif x[0]=='r':
   bit,a,b=x[1:];out += [bit]*min(b,W+1-len(out))
   if a:return out
  else:return out
  if len(out)>=W+1:return out[:W+1]
 return out

def window(s,readbit):
 q,onl,L,R=s;left=expand(L);right=expand(R)
 if onl:
  known={-i:v for i,v in enumerate(left)};known.update({i+1:v for i,v in enumerate(right)})
 else:
  known={-i-1:v for i,v in enumerate(left)};known.update({i:v for i,v in enumerate(right)})
 known[0]=readbit
 return ''.join(str(known[i])if i in known else '?'for i in range(-W,W+1))
oldstep=rt.step
counts={q:0 for q in selected}
def step(s,br,reads):
 before=len(reads);out=oldstep(s,br,reads)
 for q,bit in reads[before:]:
  if q in selected:contexts[q].add(window(s,bit));counts[q]+=1
 return out
rt.step=step
sys.argv=['check','--source',str(source),'--table',str(table),'--output',str(P/'pa215-context-extraction-runtime.json')]
ck.main();rt.step=oldstep
report=json.loads((P/'pa215-context-extraction-runtime.json').read_text());assert report['status']=='PASS'
q=74;h=0;tape=set()
for tick in range(report['startup_steps']):
 if q in selected:contexts[q].add(''.join(str(int(h+j in tape))for j in range(-W,W+1)))
 bit=int(h in tape);w,d,q=T[q,bit]
 if w:tape.add(h)
 else:tape.discard(h)
 h+=d

def trajectory(q,word,U,limit=36):
 known={i-W:int(v)for i,v in enumerate(word)if v!='?'};h=0;out={}
 for tick in range(limit+1):
  if tick>0:out.setdefault((q,h,tuple(sorted(known.items()))),tick)
  if h not in known or(q,known[h])not in U:break
  w,d,q=U[q,known[h]];known[h]=w;h+=d
 return out
results=[]
for q,r in pairs:
 for removed,retained in[(q,r),(r,q)]:
  pi=lambda z:retained if z==removed else z
  N={(z,b):(w,d,pi(t))for(z,b),(w,d,t)in T.items()if z!=removed}
  done=0;failed=[];maximum=0
  for state in(q,r):
   for word in sorted(contexts[state]):
    old=trajectory(state,word,T);new=trajectory(pi(state),word,N);common=set(old)&set(new);common={c for c in common if c[0]not in(q,r)}
    if not common:
     failed.append({'state':state,'word':word,'old_configs':len(old),'new_configs':len(new)});continue
    done+=1;maximum=max(maximum,min(max(old[c],new[c])for c in common))
  results.append({'remove':removed,'keep':retained,'certified_contexts':done,'uncertified_contexts':len(failed),'first_uncertified':failed[:2],'maximum_matching_steps':maximum})
out={'scope':'All symbolic runtime read contexts plus exact concrete startup, finite13cell windows. Local success means both trajectories converge with full known tape restored before touching unknown exterior; failures are uncertified, not countermodels. No new table accepted.','table_sha256':hashlib.sha256(table.read_bytes()).hexdigest(),'pairs':pairs,'window_radius':W,'symbolic_read_counts':counts,'distinct_contexts':{q:len(cs)for q,cs in contexts.items()},'contexts':{q:sorted(cs)for q,cs in contexts.items()},'results':results}
(P/'pa215-focused-contexts.json').write_text(json.dumps(out,indent=2)+'\n')
print('CONTEXT_COUNTS',out['distinct_contexts']);print('LOCAL_RESULTS',json.dumps(results))
