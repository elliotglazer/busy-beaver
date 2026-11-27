from pathlib import Path
root=Path(__file__).resolve().parent
ns={'__file__':str(root/'engine_rejoin.py')};exec((root/'engine_rejoin.py').read_text(encoding='utf-8-sig').split('passed=0;trials=0;changed=[]')[0],ns)
k=(99,1);one=ns['one']
aa=[]
for w in (0,1):
 for d in (-1,1):
  for q in range(207):
   ac=(w,d,q)
   if all(one(k,ac,c) for c in ns['warm'][k]):
    aa.append((ac,all(one(k,ac,c) for c in ns['cold'][k])))
print(aa)

