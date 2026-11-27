from pathlib import Path
from collections import Counter
root=Path(__file__).resolve().parent
ns={'__file__':str(root/'warm_repair.py')};exec((root/'warm_repair.py').read_text(encoding='utf-8-sig').split('work=0;passed=0')[0],ns)
for q,b in [(99,1),(75,0),(68,1),(61,0),(48,0),(73,0)]:
    for label in ['warm','cold']:
        counts=Counter()
        for h,bs,n,*_ in ns[label][q,b]:
            counts[''.join(str((bs>>i)&1) for i in range(h,min(h+3,n)))]+=1
        print(q,b,label,dict(counts))

