"""Fresh semantic-nip207 decoder contexts from whole primitive replay.
Includes observed nip startup entries; no claim of correct blank initialization.
"""
from pathlib import Path
import json
R=Path(__file__).resolve().parent
ns={'__file__':str(R/'source_restricted_fold.py')}
exec(compile((R/'source_restricted_fold.py').read_text().split('trials=[];folds=[];start=time.monotonic()')[0],'setup','exec'),ns)
base=dict(ns['base']);base[17,1]=(0,-1,127);region=ns['region'];cases=[];seen={}
def add(ini,label,op):
 key=tuple(sorted(ini.items()))
 if key in seen:return
 tape=ini.copy();q=74;h=0
 for n in range(1,101):
  assert h in tape,(label,q,h)
  w,d,q=base[q,tape[h]];tape[h]=w;h+=d
  if q not in region:break
 else:raise ValueError('timeout')
 seen[key]=True;cases.append((ini,q,h,tape,label,op,n))
for path,op,arg in json.loads((R/'nip-return207-0.sites.json').read_text()):
 ini={i:0 for i in range(-1,49)};ini[-1]=ini[48]=1
 for i,b in enumerate(path):ini[i]=int(b)
 add(ini,path,op)
q=h=0;tape=set();startup_entries=0
for tick in range(43228):
 if q==209:break
 if q==74:
  ini={i:int(h+i in tape)for i in range(-1,49)};assert ini[-1]==1
  add(ini,'startup-'+str(tick),'startup');startup_entries+=1
 w,d,q=base[q,int(h in tape)]
 if w:tape.add(h)
 else:tape.discard(h)
 h+=d
assert q==209 and tick==43227
def prefix(segs,limit):
 out=[]
 for seg in segs:
  if seg[0]=='b':out.append(seg[1])
  elif seg[0]=='r':
   out.extend([seg[1]]*min(seg[3],limit-len(out)))
   if seg[2]and len(out)<limit:return out
  else:return out
  if len(out)>=limit:return out[:limit]
 return out
for entry in json.loads((R/'nip-return207-0-interior.json').read_text()):
 q,onl,L,S=entry['state'];assert not onl and prefix(L,1)==[1]
 xs=prefix(S,40);ini={-1:1,**dict(enumerate(xs))};add(ini,'interior-'+str(entry['site']),'interior')
ns.update(base=base,cases=cases)
print(json.dumps({'nip_complete_cases':len(cases),'nip_startup_entries':startup_entries}))
