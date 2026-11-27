from inspect_new_fold import *
retained={q for q,ns in e.groups.items() if any(n in np for n in ns)}|{q for q,b in e.T if q not in e.groups}
for q in sorted({q for q,b in e.T}):
 tape={-1:0,0:1};h=0;st=q
 for step in range(1,31):
  if h not in tape:break
  w,d,st=e.T[st,tape[h]];tape[h]=w;h+=d
  if st==189 and h==1 and tape=={-1:0,0:1}:
   print('provider',q,'steps',step,'retained',q in retained);break
print('B aliases',[(q,e.paths[q])for q,ns in e.groups.items()if B in ns])
