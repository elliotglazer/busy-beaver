"""Synthesize one merged PA decoder row against complete finite contexts.
Any passing candidate still needs independent whole-runtime validation.
"""
from pathlib import Path
import hashlib,json,sys,time
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'pa'))
import contextual_fold as cf

def passes(table,case,drop,keep,free,action):
    goal,gh,initial,final,*_=case
    q,h=cf.ENTRY,0;tape=initial.copy()
    for _ in range(160):
        if h not in tape or (q,tape[h]) not in table:return False
        w,d,z=action if q==keep and tape[h]==free else table[q,tape[h]]
        q=keep if z==drop else z;tape[h]=w;h+=d
        if q==goal and h==gh and tape==final:return True
    return False

def main():
    table=cf.read(cf.PA);region=cf.region_of(table)
    cases,info=cf.collect(table,region)
    assert all(cf.passes(table,c) for c in cases)
    hits={q:set() for q in region}
    for i,c in enumerate(cases):
        for q in c[5]:hits[q].add(i)
    pairs=[]
    for drop in sorted(region-{cf.ENTRY}):
        for keep in sorted(region-{cf.ENTRY,drop}):
            if keep>=drop:continue
            for free in (0,1):
                if table[drop,1-free]!=table[keep,1-free]:continue
                affected=sorted(hits[drop]|hits[keep])
                pairs.append((len(affected),drop,keep,free,affected))
    pairs.sort();states=sorted({q for q,b in table})
    started=time.monotonic();trials=0;records=[];found=[]
    for count,drop,keep,free,affected in pairs:
        actions=[(w,d,z) for w in (0,1) for d in (-1,1) for z in states if z!=drop]
        witnesses=[];tested=0
        for action in actions:
            trials+=1;tested+=1
            order=list(dict.fromkeys(witnesses+affected))
            bad=next((i for i in order if not passes(table,cases[i],drop,keep,free,action)),None)
            if bad is not None:
                if bad not in witnesses:witnesses.append(bad)
            else:
                candidate={(q,b):(w,d,keep if z==drop else z) for (q,b),(w,d,z) in table.items() if q!=drop}
                candidate[keep,free]=action
                assert all(cf.passes(candidate,c) for c in cases)
                raw=f'#! start {cf.START}\n'+''.join(f'{q} {b} {w} {"R" if d==1 else "L"} {z}\n' for (q,b),(w,d,z) in sorted(candidate.items()))
                path=ROOT/f'pa195-helper-{drop}-{keep}.native.tm';path.write_bytes(raw.encode())
                found.append({'drop':drop,'keep':keep,'free_bit':free,'action':action,'table':str(path),'states':len(candidate)//2,'sha256':hashlib.sha256(raw.encode()).hexdigest(),'accepted':False})
                break
            if time.monotonic()-started>120:break
        records.append({'drop':drop,'keep':keep,'free_bit':free,'affected_cases':count,'tested_actions':tested,'discriminator_case_ids':witnesses})
        if found or time.monotonic()-started>120:break
    receipt={'status':'CANDIDATE_NEEDS_FULL_RUNTIME' if found else 'NO_CANDIDATE','scope':'One-row-common mergers; synthesize the other row over all remaining states, both writes and directions.','baseline_sha256':hashlib.sha256(cf.PA.read_bytes()).hexdigest(),'context_collection':info,'pairs_available':len(pairs),'pairs_checked':len(records),'trials':trials,'seconds':time.monotonic()-started,'found':found,'records':records,'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    (ROOT/'pa-helper-synthesis-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({k:v for k,v in receipt.items() if k!='records'},indent=2))
if __name__=='__main__':main()
