"""Full-tape replay of a pinned candidate against independently decoded source."""
from pathlib import Path
import argparse,hashlib,json,random,time
from collections import Counter
import independent_replay194 as r

root=Path(__file__).resolve().parent
ap=argparse.ArgumentParser();ap.add_argument('--table',required=True);ap.add_argument('--sites',required=True);ap.add_argument('--output',required=True)
args=ap.parse_args();table_path=root/args.table;source_path=root/args.sites
r.SITES=json.loads(source_path.read_bytes());r.PC={p:i for i,(p,_,_) in enumerate(r.SITES)};r.DEPTH=max(map(len,r.PC))
r.TABLE,r.INDEX,r.START=r.read_table(table_path);r.HALT=r.INDEX['halt'];r.ENTRY=r.INDEX['d:0']
rng=random.Random(187220261119);steps=0;maximum=0;counts=Counter();started=time.perf_counter()
for pc,(path,op,a) in enumerate(r.SITES):
    for j in range(24):
        regs=[j]*9 if j<3 else [rng.randrange(32 if j==3 else 2+(j%10)*2) for _ in range(9)]
        if j>=4 and op=='CD':regs[a]=1+rng.randrange(18) if j%2 else 0
        spare_count=j if j<3 else 32 if j==3 else 1+rng.randrange(12)
        spares=[0 if j<3 else rng.randrange(8) for _ in range(spare_count)]
        frame=(pc,r.CENTER,r.CENTER+r.DEPTH+11+(j%4)*9,regs,spares)
        ticks,expected,_=r.complete(frame);steps+=ticks;maximum=max(maximum,ticks)
        counts[op]+=1;counts['frames']+=1
        if expected is None:counts['halt_frames']+=1
    if pc%500==0:print(json.dumps({'checked_addresses':pc+1,'steps':steps}),flush=True)
result={'states':r.HALT,'counts':dict(counts),'steps':steps,'maximum_primitive_steps':maximum,'elapsed_seconds':time.perf_counter()-started,
        'random_seed':187220261119,'sha256':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (table_path,source_path,Path(__file__))},
        'scope':'24 complete tape configurations per source address; not an unbounded correctness proof'}
(root/args.output).write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
