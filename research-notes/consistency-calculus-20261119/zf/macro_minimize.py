"""Bounded, universally sound local TM macro contraction and bisimulation.

Each contracted row is checked on ALL assignments to initially unobserved
tape cells it reads. Its final action must be one legal TM step, with every
other cell restored. No intermediate halt is allowed. Thus each new step
simulates a positive bounded number of old steps on every tape.
"""
import argparse, hashlib, json, time
from pathlib import Path

def read_table(path):
    rows={}
    for line in path.read_text().splitlines():
        if not line or line.startswith('#'): continue
        q,b,w,d,t=line.split()
        rows[int(q),int(b)]=(int(w),1 if d=='R' else -1,int(t) if t.isdigit() else -1)
    states={q for q,b in rows}
    # Published table uses state count as halt destination.
    return {k:(w,d,t if t in states else -1) for k,(w,d,t) in rows.items()}

def contract(table,q,b,depth):
    # State: q, head, initial known cells, current overrides, trace.
    frontier=[(q,0,{0:b},{},[])]
    for tick in range(depth):
        nxt=[]
        for st,h,ini,cur,trace in frontier:
            if st==-1: return None
            for val in ([cur[h]] if h in cur else [ini[h]] if h in ini else [0,1]):
                ii=dict(ini); ii.setdefault(h,val)
                cc=dict(cur); w,d,t=table[st,val]; cc[h]=w
                nxt.append((t,h+d,ii,cc,trace+[(st,h,val,w,d,t)]))
        if len(nxt)>512: return None
        frontier=nxt
    summaries=[]
    for st,h,ini,cur,trace in frontier:
        if abs(h)!=1:return None
        if any(cur.get(p,v)!=v for p,v in ini.items() if p!=0):return None
        summaries.append((cur.get(0,b),h,st))
    if len(set(summaries))!=1:return None
    return summaries[0],len(frontier)

def minimize(table,start=0):
    states=sorted({q for q,b in table}); blocks={q:0 for q in states}; blocks[-1]=-1
    while True:
        keys={}; new={-1:-1}
        for q in states:
            key=tuple((w,d,blocks[t]) for w,d,t in [table[q,0],table[q,1]])
            new[q]=keys.setdefault(key,len(keys))
        if all(new[q]==blocks[q] for q in states):break
        blocks=new
    out={}
    for q in states:
        for b in (0,1):
            w,d,t=table[q,b];out[blocks[q],b]=(w,d,blocks[t])
    reachable={blocks[start]}; todo=list(reachable)
    while todo:
        q=todo.pop()
        for b in (0,1):
            t=out[q,b][2]
            if t!=-1 and t not in reachable:reachable.add(t);todo.append(t)
    order=[blocks[start]]+sorted(reachable-{blocks[start]}); remap={q:i for i,q in enumerate(order)};remap[-1]=-1
    out2={(remap[q],b):(w,d,remap[t]) for (q,b),(w,d,t) in out.items() if q in reachable}
    return out2,blocks

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--table',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);ap.add_argument('--max-depth',type=int,default=9);a=ap.parse_args()
    start=time.monotonic(); original=read_table(a.table); direct,blocks=minimize(original)
    proposals=[]
    for (q,b),old in original.items():
        for depth in range(3,a.max_depth+1,2):
            res=contract(original,q,b,depth)
            if res and res[0]!=old:
                act,cases=res; proposals.append({'q':q,'read':b,'depth':depth,'old':old,'new':act,'cases':cases});break
    # Simultaneous replacement remains sound: each row is an old-machine path.
    changed=dict(original)
    for p in proposals:changed[p['q'],p['read']]=tuple(p['new'])
    reduced,classes=minimize(changed)
    def emit(name,t):
        n=len(t)//2
        (a.out/name).write_text(''.join(f'{q} {b} {w} {"R" if d==1 else "L"} {n if z==-1 else z}\n' for (q,b),(w,d,z) in sorted(t.items())))
    emit('contracted.tm',reduced)
    report={'status':'BOUNDED_EXACT_MACRO_EXPERIMENT','input_sha256':hashlib.sha256(a.table.read_bytes()).hexdigest(),'original_states':len(original)//2,'direct_bisimulation_states':len(direct)//2,'contracted_reachable_states':len(reduced)//2,'max_depth':a.max_depth,'proposals':proposals,'seconds':time.monotonic()-start,'internal_calibration':'Not supplied by this optimization. Any ordinary consistency equivalence must be established independently.'}
    (a.out/'macro-receipt.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='proposals'}));print('row contractions',len(proposals))
if __name__=='__main__':main()
