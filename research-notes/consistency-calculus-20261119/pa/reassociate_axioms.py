"""Bounded grammar-sharing search preserving the exact PA primitive word and CFG."""
from pathlib import Path
import sys,json,time,random,hashlib
from collections import Counter
from functools import lru_cache
ROOT=Path(__file__).resolve().parent
OLD=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes')
sys.path.insert(0,str(OLD/'formula-encoding'/'pa196-backend'))
sys.path.insert(0,str(OLD/'physical-folds'))
import baseline as e
from ci1_tail_guard import ci1_bad_sites
@lru_cache(None)
def zero(t):
    if e.s.leaf(t):return 0,0,0
    a,b=zero(t[0]),zero(t[1]);lead=a[0]+1
    return lead,max(lead,a[1],b[1]),1+max(a[2],b[2])
@lru_cache(None)
def nodes(t):
    return frozenset([t]) if e.s.leaf(t) else nodes(t[0])|nodes(t[1])|{t}
def join(xs,known,rng):
    xs=list(xs)
    while len(xs)>1:
        cc=Counter(zip(xs,xs[1:]));options=[]
        for ab,count in cc.items():
            z=zero(ab)
            if z[1]>6 or z[2]>40:continue
            cost=int(ab not in known);benefit=count-cost
            score=(benefit, int(ab in known),-z[2],rng.random())
            options.append((score,ab))
        if not options:return None
        _,chosen=max(options,key=lambda x:x[0]);ys=[];i=0
        while i<len(xs):
            if i+1<len(xs) and (xs[i],xs[i+1])==chosen:ys.append(chosen);i+=2
            else:ys.append(xs[i]);i+=1
        known.add(chosen);xs=ys
    return xs[0]
def main():
    began=time.monotonic();tree=e.tree;oldrows=e.s.sites(tree);oldcfg=e.s.graph_intervals(oldrows)
    spans=[(503,3658),(503,2258),(2258,3658),(2746,3557)]
    records=[];best=[];rng=random.Random(191)
    for lo,hi in spans:
        toks=[k for k,_,_ in e.tokenize(tree,lo,hi)];seq=[e.mac[k] for k in toks]
        assert sum((e.flat(x) for x in seq),())==e.flat(tree)[lo:hi]
        for it in range(160):
            if time.monotonic()-began>115:break
            known=set(nodes(tree));part=join(seq,known,rng)
            if part is None:continue
            cand=e.sp.apply_closed_splices(tree,{(lo,hi):part});m=e.s.metrics(cand)
            record={'span':[lo,hi],'iteration':it,'metrics':m};records.append(record)
            if m['dag_nodes']>184 or m['maximum_zero_run']>6:continue
            rows=e.s.sites(cand)
            assert e.flat(cand)==e.flat(tree)
            assert e.s.graph_intervals(rows)==oldcfg
            if ci1_bad_sites(rows):continue
            raw=e.s.compact(rows);digest=hashlib.sha256(raw).hexdigest()
            if any(b['sha256']==digest for b in best):continue
            name=f'reassociated-{len(best)}.sites.json';(ROOT/name).write_bytes(raw)
            record.update(file=name,sha256=digest);best.append(record)
            print(json.dumps(record),flush=True)
    result={'status':'EXACT_WORD_CFG_REASSOCIATIONS_ONLY','baseline_metrics':e.s.metrics(tree),'trials':len(records),'seconds':time.monotonic()-began,'best_metric':min((r['metrics']['dag_nodes'] for r in records),default=None),'candidates':sorted(best,key=lambda r:r['metrics']['dag_nodes']),'records':records}
    (ROOT/'reassociation-results.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:v for k,v in result.items() if k not in('records','candidates')}),flush=True)
if __name__=='__main__':main()
