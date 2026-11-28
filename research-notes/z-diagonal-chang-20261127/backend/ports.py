from intake import *
from collections import defaultdict
# Normalize jumps at boundaries, as in the source's arithmetic-site correspondence.
def norm(i):
 seen=set()
 while S['cfg'][i][0]=='jump':
  assert i not in seen;seen.add(i);i=S['cfg'][i][1]
 return i
def edges(i):return [norm(j) for j in S['cfg'][i][2:]] if S['cfg'][i][0] in ('inc','dec') else []
def exits(lo,hi):
 origin=mapped(lo);end=mapped(hi);seen={origin};work=[origin]
 while work:
  i=work.pop()
  for v in edges(i):
   if v==end:continue
   if not origin<=v<end:return False
   if v not in seen:seen.add(v);work.append(v)
 return True
# Pick a fully isolated donor occurrence per macro, well away from the replaced block.
ports={}
for i,(k,l,h) in sorted(bind.items()):
 if k not in ports and k not in ('readD','readH') and exits(l,h):ports[k]=(mapped(l),mapped(h))
print(ports, 'trigger',mapped(bind[164][1]),'end',mapped(bind[304][2]))
tab={}
for line in (D/'zf192.tm').read_text().splitlines():
 q,b,w,dr,n=line.split();tab[int(q),int(b)]=(int(w),1 if dr=='R' else -1,int(n))
def window(i):
 p=S['sites'][i][0]
 return {k for k in range(47) if k not in (39,46) and not (0<=38-k<len(p) and p[38-k]=='1')}
bad=[]; cases=0
for i in range(len(S['cfg'])):
 if i in removed:continue
 t=window(i);op=S['cfg'][i]
 def run(q,h,end,force=False):
  for tick in range(250):
   if not tick and force:pass
   elif end(q,h):return q,h
   if q==157 and h!=38:bad.append((i,q,h))
   w,dr,q=tab[q,int(h in t)]
   if w:t.add(h)
   else:t.discard(h)
   h+=dr
  raise AssertionError(i)
 q,h=run(157,38,lambda q,h:(q==157 and h==38) if op[0]=='jump' else q==192 if op[0]=='halt' else h==0,True)
 cases+=1
 if op[0] not in ('inc','dec'):continue
 for q in ([117] if op[0]=='inc' else [117,129]):
  t=window(i);run(157,38,lambda q,h:h==0,True);t.add(0)
  run(q,1,lambda q,h:q==157 and h==38);cases+=1
q=h=0;t=set();early=[]
for tick in range(44181):
 if q==157:early.append((tick,h))
 w,dr,q=tab[q,int(h in t)]
 if w:t.add(h)
 else:t.discard(h)
 h+=dr
print('WINDOW',cases,'interior bad',len(bad),bad[:9],'startup',q,h,'first earlier',early[:5],'max-right',max(t)-h)
