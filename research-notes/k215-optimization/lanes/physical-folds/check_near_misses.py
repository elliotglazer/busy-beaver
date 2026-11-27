import search_two_row as q
import json,time
q.R=6;q.STEPS=48;q.DEPTH=8
q.allowed.cache_clear();q.oldprefix.cache_clear()
xs=json.loads((q.OUT/'two-row-repair-result.json').read_text())['near_misses'];rs=[]
for x in xs:
 v=x['removed'];t=x['replacement'];key=tuple(x['patch_key']);a=tuple(x['patch_action']);patch=(key,a);bad=None;passed=0
 for s,ns in ((v,t),(key[0],key[0])):
  for w in q.allowed(s):
   if s==key[0] and w[q.R]!=key[1]:continue
   if q.chk(s,ns,w,v,t,patch) is None:
    bad={'old_start':s,'new_start':ns,'word':''.join(map(str,w)),'head':q.R};break
   passed+=1
  if bad:break
 r=dict(x,depth=q.DEPTH,radius=q.R,max_steps=q.STEPS,passed_cases=passed,first_failure=bad);rs.append(r);print(r,flush=True)
(q.OUT/'near-miss-deeper-check.json').write_text(json.dumps(rs,indent=2)+'\n')
