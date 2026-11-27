from inspect_new_fold import *
retained={q for q,ns in e.groups.items() if any(n in np for n in ns)}|{q for q,b in e.T if q not in e.groups}
for q in sorted(retained):
 cert=[]
 for p in np[A]:
  tape={-1:1,**{i:int(x) for i,x in enumerate(p+'1')}};before=dict(tape);h=len(p);st=q
  for step in range(1,151):
   if h not in tape:break
   w,d,st=e.T[st,tape[h]];tape[h]=w;h+=d
   if st==189 and h==len(p)+1 and tape==before:cert.append(step);break
 if len(cert)==len(np[A]):print('CONTEXT PROVIDER',q,cert)
