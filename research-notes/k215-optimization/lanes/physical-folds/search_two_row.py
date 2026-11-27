from search_history_redirect import *
from functools import lru_cache
R=5; STEPS=24; DEPTH=4
@lru_cache(None)
def allowed(v):return tuple(words_deep(v,DEPTH,R))
@lru_cache(None)
def oldprefix(s,word):return {(q,h,w):n for q,h,w,n in prefixes(s,word,None,None,STEPS,R) if n>0}
def newprefix(s,word,v,t,patch):
 word=list(word);h=R
 yield s,h,tuple(word),0
 for n in range(STEPS):
  if not 0<=h<len(word) or (s,word[h]) not in T:return
  w,d,q=patch[1] if (s,word[h])==patch[0] else T[s,word[h]]
  word[h]=w;h+=d;s=t if q==v else q
  yield s,h,tuple(word),n+1

def chk(s,new_s,word,v,t,patch):
 old=oldprefix(s,word)
 for q,h,w,n in newprefix(new_s,word,v,t,patch):
  if q!=v and (n>0 or new_s!=s) and (q,h,w) in old:return old[q,h,w],n
 return None

def probes(ws):return ws[::max(1,len(ws)//12)]+ws[-1:]

def main():
 st=time.time(); tested=0;stage1=0;stage2=0;found=[];near=[]
 pairs=json.loads((OUT/'history-4-redirection-result.json').read_text())['probe_survivors']
 actions=sorted(set(T.values()))
 for v,t in pairs:
  ws=allowed(v);firstbad=next((w for w in ws if chk(v,t,w,v,t,((-1,-1),(0,1,0))) is None),None)
  if firstbad is None:continue
  # Try repair only on the first six executed rows of the rejected rerouting.
  trace=list(prefixes(t,firstbad,v,t,6,R)); keys=[]
  for q,h,w,n in trace[:-1]:
   if 0<=h<len(w) and q!=v and (q,w[h]) in T and T[q,w[h]][2]!=v and (q,w[h]) not in keys:keys.append((q,w[h]))
  for key in keys:
   kw=tuple(w for w in allowed(key[0]) if w[R]==key[1])
   if not kw:continue
   for act in actions:
    if act==T[key] or act[2]==v:continue
    tested+=1;patch=(key,act)
    if chk(v,t,firstbad,v,t,patch) is None:continue
    stage1+=1
    if not all(chk(key[0],key[0],w,v,t,patch) is not None for w in probes(kw)):continue
    if not all(chk(v,t,w,v,t,patch) is not None for w in probes(ws)):continue
    stage2+=1; near.append({'removed':v,'replacement':t,'patch_key':key,'patch_action':act})
    a=[chk(key[0],key[0],w,v,t,patch) for w in kw]
    if any(x is None for x in a):continue
    b=[chk(v,t,w,v,t,patch) for w in ws]
    if any(x is None for x in b):continue
    c={'removed':v,'replacement':t,'patch_key':key,'patch_action':act,'cases_removed':len(ws),'cases_patch':len(kw),'max_old':max(x[0] for x in a+b),'max_new':max(x[1] for x in a+b)}
    found.append(c);print('PASS',c,flush=True)
  print('PAIR',v,t,'tested',tested,'stage1',stage1,'stage2',stage2,flush=True)
 result={'source_sha256':hashlib.sha256(SRC.read_bytes()).hexdigest(),'seconds':time.time()-st,'depth':DEPTH,'radius':R,'steps':STEPS,'pairs':pairs,'patches_tested':tested,'stage1_survivors':stage1,'stage2_survivors':stage2,'near_misses':near,'certified_candidates':found}
 (OUT/'two-row-repair-result.json').write_text(json.dumps(result,indent=2)+'\n'); print(json.dumps(result),flush=True)
if __name__=='__main__':main()

