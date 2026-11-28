import hashlib,json
from pathlib import Path
d=Path(__file__).resolve().parent
obj=json.loads((d/'fused.json').read_bytes())
raw=json.loads((d/'fused-raw.json').read_bytes())
mask=(d/'fused-mask.bin').read_bytes()
text=(d/'fused.tm').read_bytes()
mp=obj['map']
assert obj['size']==1492 and mp[0]==0 and len(raw)==len(mask)==2*len(mp)
assert hashlib.sha256(text).hexdigest()==obj['sha256']
assert hashlib.sha256(mask).hexdigest()==obj['maskHash']
T={}
for line in text.decode('ascii').splitlines():
    q,b,w,dr,t=line.split()
    key=int(q),int(b)
    assert key not in T and dr in ('R','L') and w in ('0','1')
    T[key]=(int(w),dr,int(t))
assert set(T)=={(q,b) for q in range(1492) for b in (0,1)}
assert all(0<=t<=1492 for _,_,t in T.values())
used=set()
for i,flag in enumerate(mask):
    assert flag in (0,1)
    if not flag: continue
    q,b=divmod(i,2); a=raw[i]; t=a//4
    assert 0<=mp[q]<1492 and 0<=t<=len(mp)
    endpoint=1492 if t==len(mp) else mp[t]
    assert (endpoint==1492)==(t==len(mp))
    assert T[mp[q],b]==(a&1,'R' if a&2 else 'L',endpoint)
    used.add(mp[q])
assert used==set(range(1492)) and sum(mask)==3022
print(obj['sha256'],len(used),sum(mask))
