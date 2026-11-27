"""Joint synthesis of two incoming rewrites, including mutually dependent paths."""
from collections import defaultdict
from pathlib import Path
import hashlib
import itertools
import json
import time
from incoming_partition import cf,masks

HERE=Path(__file__).resolve().parent
UNKNOWN=object()

def contexts(tab,cases,eligible):
    out=defaultdict(lambda:defaultdict(set))
    for goal,gh,initial,final,steps,*_ in cases:
        offset=1-min(initial)
        known,ones=masks(initial,offset)
        _,goalbits=masks(final,offset)
        p=1<<offset
        goalp=1<<(gh+offset)
        q=cf.ENTRY
        seen=set()
        for _ in range(steps):
            k=(q,int(bool(ones&p)))
            w,d,z=tab[k]
            if z in eligible and z not in seen:
                out[z][k].add((p,known,ones,goal,goalp,goalbits))
                seen.add(z)
            ones=(ones|p) if w else (ones&~p)
            p=p<<1 if d==1 else p>>1
            q=z
    return out

def run(tab,region,edits,first,ctx):
    p,known,ones,goal,goalp,goalbits=ctx
    action=edits[first]
    for i in range(110):
        if action is UNKNOWN:return None
        w,d,q=action
        ones=(ones|p) if w else (ones&~p)
        p=p<<1 if d==1 else p>>1
        if q not in region:return q==goal and p==goalp and ones==goalbits
        if not p&known:return False
        key=(q,int(bool(ones&p)))
        action=edits.get(key,tab[key])
    return False

def main():
    tab=cf.read(cf.PA)
    region=cf.region_of(tab)
    cases,info=cf.collect(tab,region)
    incoming=defaultdict(list)
    for k,(_,_,z) in tab.items():
        if k[0]!=z:incoming[z].append(k)
    candidates={q:ks for q,ks in incoming.items() if
                q in region-{cf.ENTRY} and len(ks)==2 and all(k[0] in region for k in ks)}
    groups=contexts(tab,cases,candidates)
    states=sorted({q for q,_ in tab}|{cf.HALT})
    rows=[]
    found=[]
    started=time.monotonic()
    for drop,(a,b) in sorted(candidates.items()):
        if time.monotonic()-started>100:break
        g={key:sorted(groups[drop][key]) for key in (a,b)}
        all_actions=[(w,d,z) for z in states if z!=drop for w in (0,1) for d in (-1,1)]
        domains={}
        for key,other in ((a,b),(b,a)):
            dom=[]
            edits={other:UNKNOWN}
            for act in all_actions:
                edits[key]=act
                if all(run(tab,region,edits,key,c) is not False for c in g[key]):
                    dom.append(act)
            domains[key]=dom
        row={'drop':drop,'edges':[a,b],'pre_counts':[len(g[a]),len(g[b])],
             'partial_domains':[len(domains[a]),len(domains[b])],'pairs_probed':0}
        rows.append(row)
        ordered=[(k,c) for k in (a,b) for c in g[k]]
        fail_first=[]
        for aa,bb in itertools.product(domains[a],domains[b]):
            row['pairs_probed']+=1
            edits={a:aa,b:bb}
            if any(not run(tab,region,edits,k,c) for k,c in fail_first):continue
            bad=next(((k,c) for k,c in ordered if not run(tab,region,edits,k,c)),None)
            if bad:
                fail_first=[bad]+fail_first[:9]
                continue
            candidate={k:edits.get(k,v) for k,v in tab.items() if k[0]!=drop}
            assert all(cf.passes(candidate,c) for c in cases)
            name=f'coupled-incoming-{drop}.native.tm'
            raw=''.join(f'{q} {b} {w} {"R" if d==1 else "L"} {z}\n'
                        for (q,b),(w,d,z) in sorted(candidate.items())).encode()
            (HERE/name).write_bytes(raw)
            found.append({'drop':drop,'edits':[(k,v) for k,v in edits.items()],
                          'file':name,'sha256':hashlib.sha256(raw).hexdigest()})
            break
        if found:break
    receipt={'scope':'all two external incoming edges; fixed complete-context first-exit fuel 110',
             'eligible':len(candidates),'tested_states':len(rows),'per_state':rows,'found':found,
             'base_contexts':info,'elapsed_after_collection':time.monotonic()-started}
    (HERE/'coupled-incoming.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({k:v for k,v in receipt.items() if k!='per_state'}))

if __name__=='__main__':
    main()
