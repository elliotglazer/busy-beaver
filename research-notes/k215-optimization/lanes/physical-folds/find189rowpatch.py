from inspect_new_fold import *
retained={q for q,ns in e.groups.items() if any(n in np for n in ns)}|{q for q,b in e.T if q not in e.groups}
solutions=[]
for q in sorted(retained):
 for w0 in (0,1):
  for d0 in (-1,1):
   patch=(w0,d0,q);cert=[]
   for p in np[A]:
    tape={-1:1,**{i:int(x)for i,x in enumerate(p+'1')}};before=dict(tape);h=len(p)-1;st=156
    assert tape[h]==0
    for step in range(1,151):
     if h not in tape or (st,tape[h]) not in e.T:break
     w,d,st=patch if (st,tape[h])==(156,0) else e.T[st,tape[h]]
     tape[h]=w;h+=d
     if st==189 and h==len(p)+1 and tape==before:cert.append(step);break
   if len(cert)==len(np[A]):solutions.append((patch,cert));print('REPAIR',patch,cert)
(HERE/'fold189-helper-search.json').write_text(json.dumps({'solutions':solutions,'targets':len(retained),'patches':4*len(retained),'step_bound':150},indent=2)+'\n')

