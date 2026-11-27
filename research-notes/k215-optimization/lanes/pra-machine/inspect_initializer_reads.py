from pathlib import Path
import json
from blank_initializer import read_table
P=Path(__file__).parent
T=read_table(P/'pra328-counter-start/machine.native.tm')
I=json.loads((P/'pra328-counter-start/initializer.json').read_text())
K=read_table(P/'pa-cd2safe-allocated100/repaired.native.tm')
T={k:(w,d,1 if n==1403 else n)for k,(w,d,n)in T.items()if k[0]!=1403}
q=I['native_start'];head=0;tape=set();reads={};trace=[]
for tick in range(20000):
    if q==84:break
    b=int(head in tape);reads.setdefault(q,set()).add(b);trace.append((q,b))
    w,d,q=T[q,b]
    if w:tape.add(head)
    else:tape.discard(head)
    head+=d
assert head==0 and tape==set(I['one_cells'])
ks={q for q,b in K};cats={str(c):[q for q,r in reads.items()if q not in ks and sorted(r)==c]for c in([0],[1],[0,1])}
print(json.dumps({'steps':tick,'categories':cats},indent=2))
