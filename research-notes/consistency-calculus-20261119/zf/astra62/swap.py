"""Make Shift observe old T only by changing its arithmetic tail to a swap."""
from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent
ns={'__file__':str(root/'split_price.py')}
exec((root/'split_price.py').read_text(encoding='utf-8-sig').split('def run(protect_fail,keepzero):')[0],ns)
globals().update({k:ns[k] for k in ['base','source','prefix','patch','push','donor','entry','state_at']})
rr=json.loads((root/'ax-implicit-mp.sites.json').read_text())
pp=[p for p,o,n in source if o=='CI' and n==1 and [r[1:] for r in source if r[0].startswith(p[:-1])]==[['CI',1],['CC',2]]][0][:-1]
target=state_at(pp); site=prefix(4332)[:-1] # old ordinal 4333 in fall-through206
print('before',site,[(p,o,n) for p,o,n in source if p.startswith(site)],pp,target)
assert [r[1:] for r in source if r[0].startswith(site)]==[['CI',1],['CI',6],['CC',3]]
T=dict(base);patch(T,prefix(4221),(1,1,push));patch(T,prefix(4302)[:-3],(1,1,donor))
patch(T,site,(1,1,target))
states=set();todo=[0]
while todo:
    q=todo.pop()
    if q in states or q==206:continue
    states.add(q);todo.extend(T[q,b][2] for b in (0,1))
names={q:i for i,q in enumerate(sorted(states))};names[206]=len(states)
lit=''.join(f'{names[q]} {b} {w} {"R" if d==1 else "L"} {names[t]}\n' for (q,b),(w,d,t) in sorted(T.items()) if q in states)
stem='implicit-swap'
(root/(stem+'.tm')).write_bytes(lit.encode())
new=[]
for p,o,n in rr:
    if p==site+'0':
        new.extend([[site+'0','CI',1],[site+'1','CC',2]])
    elif not p.startswith(site):
        new.append([p,o,n])
(root/(stem+'.sites.json')).write_text(json.dumps(new,separators=(',',':')))
out={'states':len(states),'sha256':hashlib.sha256(lit.encode()).hexdigest(),'decoder_entry':names[entry],'source_instructions':len(new),'base_names':names,'source_sha256':hashlib.sha256((root/(stem+'.sites.json')).read_bytes()).hexdigest()}
(root/(stem+'-receipt.json')).write_text(json.dumps(out,indent=2))
print(out['states'],out['sha256'])

