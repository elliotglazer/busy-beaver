"""Reroute every incoming edge of a multiply-entered decoder state separately."""
import hashlib
import itertools
import json
from pathlib import Path
import sys
import time
from collections import defaultdict

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import contextual_fold as cf

def masks(tape,offset):
    return sum(1<<(i+offset) for i in tape),sum(1<<(i+offset) for i,b in tape.items() if b)

def verify_action(table,region,action,context,fuel=110):
    p,known,ones,dest,goalpos,goalbits=context
    w,d,q=action
    ones=(ones|p) if w else (ones&~p)
    p=p<<1 if d==1 else p>>1
    for _ in range(fuel):
        if q not in region:
            return q==dest and p==goalpos and ones==goalbits
        if not p&known:
            return False
        w,d,q=table[q,int(bool(ones&p))]
        ones=(ones|p) if w else (ones&~p)
        p=p<<1 if d==1 else p>>1
    return False

def collect(table,region,cases):
    visits=defaultdict(set)
    for goal,gh,initial,final,steps,*_ in cases:
        offset=1-min(initial)
        known,ones=masks(initial,offset)
        _,goalbits=masks(final,offset)
        p=1<<offset
        gp=1<<(gh+offset)
        q=cf.ENTRY
        for _ in range(steps):
            key=(q,int(bool(ones&p)))
            visits[key].add((p,known,ones,goal,gp,goalbits))
            w,d,q=table[key]
            ones=(ones|p) if w else (ones&~p)
            p=p<<1 if d==1 else p>>1
        assert (q,p,ones)==(goal,gp,goalbits)
    return visits

def run():
    table=cf.read(cf.PA)
    region=cf.region_of(table)
    cases,counts=cf.collect(table,region)
    visits=collect(table,region,cases)
    targets=sorted({q for q,_ in table}|{cf.HALT})
    incoming=defaultdict(list)
    for row,(_,_,target) in table.items():
        incoming[target].append(row)
    findings=[]
    cert=[]
    attempts=cases_checked=0
    start=time.monotonic()
    for drop in sorted(region-{cf.ENTRY}):
        edges=incoming[drop]
        if len(edges)<2 or any(q not in region for q,b in edges):
            continue
        alternatives=[]
        edge_info=[]
        for key in sorted(edges,key=lambda key:len(visits[key])):
            contexts=sorted(visits[key])
            actions=[(w,d,z) for z in targets if z!=drop for d in (-1,1) for w in (0,1)]
            attempts+=len(actions)
            for ctx in contexts:
                cases_checked+=len(actions)
                actions=[a for a in actions if verify_action(table,region,a,ctx)]
                if not actions:
                    break
            edge_info.append([key,len(contexts),len(actions)])
            if not actions:
                break
            alternatives.append((key,actions))
        cert.append({'drop':drop,'incoming':len(edges),'checked':edge_info})
        if len(alternatives)!=len(edges):
            continue
        for combo in itertools.islice(itertools.product(*(a for _,a in alternatives)),256):
            changed={key:a for (key,_),a in zip(alternatives,combo)}
            candidate={key:changed.get(key,val) for key,val in table.items() if key[0]!=drop}
            if not all(cf.passes(candidate,c) for c in cases):
                continue
            fname=f'incoming-partition-{drop}.tm'
            raw=''.join(f'{q} {b} {w} {"R" if d==1 else "L"} {z}\n'
                        for (q,b),(w,d,z) in sorted(candidate.items())).encode()
            (HERE/fname).write_bytes(raw)
            findings.append({'drop':drop,'actions':[(k,v) for k,v in changed.items()],
                             'file':fname,'sha256':hashlib.sha256(raw).hexdigest()})
            break
    result={'counts':counts,'eligible_states':len(cert),'edges_probed':sum(len(c['checked']) for c in cert),
            'actions_probed':attempts,'context_comparisons':cases_checked,'seconds_after_collection':time.monotonic()-start,
            'findings':findings,'per_state':cert}
    (HERE/'incoming-partition.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='per_state'}))

if __name__=='__main__':
    run()
