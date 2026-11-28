from pathlib import Path
import hashlib,json,random
root=Path(__file__).resolve().parent
tbl={}
for line in (root.parent/'../machines/pa184/pa184.tm').read_text().splitlines():
 q,s,w,d,t=line.split()
 tbl[int(q),int(s)]=(int(w),1 if d=='R' else -1,int(t))
def path(q,bits,k):
 p=32
 path=[(q,p,bits)]
 while q!=184 and len(path)<=k:
  m=1<<p
  w,d,q=tbl[q,int(bool(bits&m))]
  bits=(bits|m) if w else (bits&~m)
  p+=d
  path.append((q,p,bits))
 return path
rng=random.Random(184)
pairs={(q,t) for q in range(184) for t in range(q)}
for bits in [0,(1<<65)-1]+[rng.getrandbits(65) for _ in range(256)]:
 paths=[set(path(q,bits,24)) for q in range(184)]
 pairs={ (q,t) for q,t in pairs if not paths[q].isdisjoint(paths[t])}
 if not pairs: break
print('pairs',sorted(pairs))
(root/'join-search.json').write_text(json.dumps(sorted(pairs)))
