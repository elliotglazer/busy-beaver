from search_context_redirect import *

def histories(v,depth):
 if depth==0:
  yield []
 else:
  for s,b,w,d in incoming[v]:
   for hist in histories(s,depth-1):yield hist+[(s,b,w,d,v)]

def context(hist):
 tape={};h=0
 for s,b,w,d,v in hist:
  if h in tape and tape[h]!=b:return None
  tape[h]=w;h+=d
 return tuple(sorted((p-h,b) for p,b in tape.items()))

def contexts(v,depth):
 return sorted(set(c for hist in histories(v,depth) if (c:=context(hist)) is not None))

def words_deep(v,depth,radius):
 cs=contexts(v,depth)
 for word in itertools.product((0,1),repeat=2*radius+1):
  if any(all(not -radius<=p<=radius or word[radius+p]==b for p,b in c) for c in cs):yield word

def run(depth,radius=4):
 st=time.time(); near={0};front={0}
 for _ in range(depth):
  front={q for s in front for b in (0,1) if (s,b) in T for w,d,q in [T[s,b]]};near|=front
 cand=[];tested=0;surv=[]
 for v in S:
  if v in near or not incoming[v]:continue
  ws=list(words_deep(v,depth,radius))
  if not ws:continue
  probe=ws[::max(1,len(ws)//24)]+[ws[-1]]
  for t in S:
   if t==v:continue
   tested+=1
   if not all(check_word(v,t,w,30,radius) is not None for w in probe):continue
   surv.append([v,t]);cert=[]
   for w in ws:
    a=check_word(v,t,w,30,radius)
    if a is None:break
    cert.append(a)
   else:
    c={'removed':v,'replacement':t,'word_cases':len(ws),'max_steps_old':max(x[0] for x in cert),'max_steps_new':max(x[1] for x in cert),'contexts':contexts(v,depth)}
    cand.append(c);print('PASS',depth,c,flush=True)
 result={'table_sha256':hashlib.sha256(SRC.read_bytes()).hexdigest(),'depth':depth,'radius':radius,'steps_each_side':30,'tested_pairs':tested,'probe_survivors':surv,'certified_candidates':cand,'seconds':time.time()-st,'excluded_near_start':sorted(near)}
 (OUT/f'history-{depth}-redirection-result.json').write_text(json.dumps(result,indent=2)+'\n');print('DONE',depth,tested,len(surv),len(cand),result['seconds'],flush=True)
if __name__=='__main__':
 for d in (2,3,4):run(d)
