"""Independent backward distinguishability certificate and component inventory."""
from pathlib import Path
from itertools import combinations
import json,sys
from collections import Counter
D=Path(__file__).resolve().parent
B=Path(sys.argv[1])
def load(p):return json.loads(p.read_text())
raw=[(int(w),d,int(t)) for q,b,w,d,t in (s.split() for s in (D/'inputs/original.tm').read_text().splitlines())]
mask=(D/'inputs/mask.bin').read_bytes()
qs=[q for q in range(len(raw)//2) if any(mask[2*q:2*q+2])]
pairs=set(combinations(qs,2));depths=[];bad=set()
while True:
    more=set()
    for a,b in pairs-bad:
        for bit in (0,1):
            i,j=2*a+bit,2*b+bit
            if not(mask[i] and mask[j]):continue
            w,d,t=raw[i];v,e,u=raw[j]
            if (w,d)!=(v,e) or ((t==len(raw)//2)!=(u==len(raw)//2)) or tuple(sorted((t,u))) in bad:
                more.add((a,b));break
    if not more:break
    depths.append(len(more));bad.update(more)
rem=pairs-bad;nonleast=sorted({b for a,b in rem})
assert len(qs)-len(nonleast)==308 and sorted(rem)==list(map(tuple,load(D/'compatibility.json')['pairs']))
native=[int(s.split()[0]) for s in (B/'allocation/candidate.native.tm').read_text().splitlines() if not s.startswith('#')]
labels=[74]+sorted(set(native)-{74})
decoder=set(load(B/'allocation/prefix-map.json').values())
def tag(a,b):return '+'.join(sorted('decoder' if labels[q] in decoder else 'other' for q in (a,b)))
m=load(D/'map308.json');merged=[(a,b) for a,b in rem if m[a]==m[b]]
record={'initial_pairs':len(pairs),'eliminated_by_round':depths,'remaining_pairs':len(rem),'possible_nonleast':nonleast,'lower_bound':308,'candidate_pairs_by_role':dict(Counter(tag(a,b) for a,b in rem)),'selected_native_merges':[[labels[a],labels[b],tag(a,b)] for a,b in sorted(merged)]}
(D/'lower-bound.json').write_text(json.dumps(record,indent=2))
print(record)
