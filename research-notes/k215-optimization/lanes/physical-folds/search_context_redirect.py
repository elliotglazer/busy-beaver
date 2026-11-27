"""Search and certify single-state contextual redirections on literal K215.
Only finite local words are inspected, with outside reads stopping exploration.
A passing candidate has an exhaustive finite all-tape block certificate.
"""
from pathlib import Path
import itertools,json,hashlib,time
SRC=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\bb-champions-audit\zfc\Computability\BusyBeaver\Research\ZFC\candidate-k215\k215.tm')
OUT=Path(__file__).parent
T={}
for l in SRC.read_text().splitlines():
 if l.startswith('#') or not l.strip(): continue
 s,b,w,d,q=l.split(); T[int(s),int(b)]=(int(w),1 if d=='R' else -1,int(q))
S=sorted(set(s for s,b in T)); incoming={s:[] for s in S}
for (s,b),(w,d,q) in T.items():
 if q in incoming: incoming[q].append((s,b,w,d))

def prefixes(s, word, removed, replacement, steps, radius):
 word=list(word); h=radius
 yield s,h,tuple(word),0
 for n in range(steps):
  if not 0<=h<len(word) or (s,word[h]) not in T: return
  w,d,q=T[s,word[h]]; word[h]=w; h+=d; s=q
  if removed is not None and s==removed: s=replacement
  yield s,h,tuple(word),n+1

def check_word(v,t,word,steps=20,radius=4):
 old={(s,h,w):n for s,h,w,n in prefixes(v,word,None,None,steps,radius) if s!=v}
 for s,h,w,n in prefixes(t,word,v,t,steps,radius):
  if (s,h,w) in old: return old[s,h,w],n
 return None

def words(v,radius):
 # Incoming edge gives the bit immediately behind the initial head.
 contexts=sorted(set((-d,w) for s,b,w,d in incoming[v]))
 for word in itertools.product((0,1),repeat=2*radius+1):
  if any(word[radius+p]==w for p,w in contexts): yield word

def main():
 st=time.time(); candidates=[]; firstpass=[]; tested=0
 for v in S:
  if v==0 or not incoming[v]: continue
  ws=list(words(v,4))
  # Early patterns include uniform and alternating words.
  probe=sorted(ws,key=lambda x:(sum(x) not in (0,len(x)),sum(x)%2, x))[:4]
  probe += ws[::max(1,len(ws)//16)]
  for t in S:
   if t==v: continue
   tested+=1
   if not all(check_word(v,t,w) is not None for w in probe):continue
   firstpass.append([v,t])
   cert=[]
   for w in ws:
    a=check_word(v,t,w)
    if a is None: break
    cert.append(a)
   else:
    c={'removed':v,'replacement':t,'word_cases':len(ws),'max_steps_old':max(x[0] for x in cert),'max_steps_new':max(x[1] for x in cert),'contexts':sorted(set((-d,w) for s,b,w,d in incoming[v]))}
    candidates.append(c); print('PASS',c,flush=True)
 result={'table_sha256':hashlib.sha256(SRC.read_bytes()).hexdigest(),'radius':4,'steps_each_side':20,'tested_pairs':tested,'probe_survivors':firstpass,'certified_candidates':candidates,'seconds':time.time()-st}
 (OUT/'single-redirection-result.json').write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps(result),flush=True)
if __name__=='__main__':main()
