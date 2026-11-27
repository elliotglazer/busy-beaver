"""Bounded decoder-context state folding, checked on all original input cases.

The old decoder has one external entrance, a known left marker, and a finite
tree of symbolic tape cases. Generate that complete tree, then check a proposed
fold reaches the identical exit, head and tape on every case. Outside rows
are unchanged. This is a conventional finite certificate, not a kernel proof.
"""
from pathlib import Path
from collections import defaultdict
import json,time,hashlib
ROOT=Path(__file__).resolve().parent
ENTRY=74; HALT=209; OMITTED={126,178}

def read(p):
    return {(int(q),int(b)):(int(w),1 if d=='R' else -1,int(t)) for q,b,w,d,t in (l.split() for l in p.read_text().splitlines() if l.strip())}
old=read(ROOT/'baseline/data/zf209.tm');dense=read(ROOT/'baseline/data/zf207.tm')
labels=[q for q in range(210)if q not in OMITTED]
base={(labels[q],b):(w,d,labels[t])for(q,b),(w,d,t)in dense.items()}
seen=set();stack=[0]
while stack:
    q=stack.pop()
    if q in (ENTRY,HALT)or q in seen:continue
    seen.add(q);stack.extend(old[q,b][2]for b in (0,1))
region={q for q in range(209)if q not in seen and all(old[q,b][2]!=q for b in(0,1))}
assert {(q,b,w,d,t)for(q,b),(w,d,t)in old.items()if q not in region and t in region}=={(68,1,1,1,ENTRY)}
assert all(base[k]==v for k,v in old.items()if k[0]not in region)
cases=[];stack=[(ENTRY,0,{-1:1},{-1:1},0)]
while stack:
    q,h,ini,cur,n=stack.pop()
    if q not in region:cases.append((ini,q,h,cur));continue
    assert n<100
    for b in ([cur[h]]if h in cur else[0,1]):
        start=ini if h in cur else{**ini,h:b};w,d,t=old[q,b]
        after={**cur,h:w};stack.append((t,h+d,start,after,n+1))

def check(table,collect=False):
    used=defaultdict(set); maxstep=0
    for i,(ini,exitq,exith,out)in enumerate(cases):
        tape=ini.copy();q=ENTRY;h=0
        for n in range(1,101):
            if h not in tape or(q,tape[h])not in table:return False,i,n,dict(used)
            b=tape[h]
            if collect:used[q].add(b)
            w,d,q=table[q,b];tape[h]=w;h+=d
            if(q,h)==(exitq,exith)and tape==out:break
        else:return False,i,n,dict(used)
        maxstep=max(maxstep,n)
    return True,len(cases),maxstep,dict(used)

started=time.monotonic();ok,n,mx,used=check(base,True);assert ok
folds=[];trials=[];qs=sorted(region-OMITTED-{ENTRY})
for q in qs:
    for p in qs:
        if p==q:continue
        # Compatible observed actions under the proposed target identification.
        remap=lambda z:p if z==q else z
        compatible=True;rows={}
        for b in (0,1):
            actions={(w,d,remap(t))for s in(q,p)if b in used.get(s,())for w,d,t in[base[s,b]]}
            if len(actions)>1:compatible=False;break
            rows[b]=next(iter(actions))if actions else tuple(list(base[p,b])[:2]+[remap(base[p,b][2])])
        if not compatible:continue
        candidate={(s,b):(w,d,remap(t))for(s,b),(w,d,t)in base.items()if s!=q}
        for b in(0,1):candidate[p,b]=rows[b]
        ok,num,steps,_=check(candidate)
        trials.append({'removed':q,'retained':p,'pass':ok,'cases_or_first_failure':num,'steps':steps})
        if ok:
            folds.append((q,p,candidate));break
        if time.monotonic()-started>50:break
    if folds or time.monotonic()-started>50:break

report={'status':'PASS_BASELINE_AND_BOUNDED_FOLD_SEARCH','baseline_cases':len(cases),'baseline_maxsteps':mx,'baseline_states':207,'candidate_states':206 if folds else 207,'trials':trials,'observed_single_bit_states':{str(q):list(v)for q,v in used.items()if len(v)==1 and q in region},'seconds':time.monotonic()-started,'scope':'Exact original decoder contexts, sole entrance with left marker. No ordinary ConZF internal-equivalence claim.'}
if folds:
    q,p,t=folds[0];states=sorted({s for s,b in t});names={s:i for i,s in enumerate(states)};names[209]=len(states)
    (ROOT/'fold206.tm').write_text(''.join(f'{names[s]} {b} {w} {"R"if d==1 else"L"} {names[z]}\n'for(s,b),(w,d,z)in sorted(t.items())))
    report['table_sha256']=hashlib.sha256((ROOT/'fold206.tm').read_bytes()).hexdigest()
(ROOT/'decoder-fold-receipt.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
