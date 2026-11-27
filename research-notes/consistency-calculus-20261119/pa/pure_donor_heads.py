"""Bounded NF200-style physical hash-consing for PA196 head permutations.
No mutation of the original table except its root's two rows. Reused donor
subtrees are reached by a pure, symbol-preserving right-moving prefix.
Every promising table still needs complete primitive and startup validation.
"""
from pathlib import Path
from functools import cache
import sys,json,itertools,time,hashlib,argparse
HERE=Path(__file__).resolve().parent
OLD=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes')
sys.path.insert(0,str(OLD/'formula-encoding'/'pa196-backend'))
import baseline as e
SPANS=[(503,786),(786,1085),(1085,1381),(1381,1677),(1677,1908),(1908,2258)]
PERMS=list(itertools.permutations((5,4,3)))
@cache
def size(t):return 1 if e.s.leaf(t) else size(t[0])+size(t[1])

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--seconds',type=float,default=120);args=ap.parse_args()
    started=time.monotonic();donors={};prefixes={}
    def find(t,q=84,p=''):
        if p:donors.setdefault(t,q);prefixes.setdefault(t,p)
        if e.s.leaf(t):return
        for bit in (0,1):
            w,d,z=e.T[q,bit]
            if (w,d)==(bit,1):find(t[bit],z,p+str(bit))
    find(e.tree)
    physical=dict(e.T);reverse={(physical[q,0],physical[q,1]):q for q in sorted({q for q,b in physical}) if q!=84}
    nextid=max(q for q,b in physical)+1
    @cache
    def emit(t):
        nonlocal nextid
        if t in donors:return donors[t]
        if e.s.leaf(t):raise ValueError(('no pure donor leaf',t))
        l,r=emit(t[0]),emit(t[1]);arcs=((0,1,l),(1,1,r))
        if arcs in reverse:return reverse[arcs]
        q=nextid;nextid+=1;reverse[arcs]=q
        physical[q,0],physical[q,1]=arcs;return q
    @cache
    def rename(t,p):
        if e.s.leaf(t):
            o,v=t;return (o,dict(zip((5,4,3),PERMS[p])).get(v,v)) if o in('CI','CD') else t
        return rename(t[0],p),rename(t[1],p)
    def candidate(choices):
        def rec(t,at=0):
            end=at+size(t)
            for j,(lo,hi) in enumerate(SPANS):
                if lo<=at and end<=hi:return rename(t,choices[j])
            if not any(at<hi and lo<end for lo,hi in SPANS):return t
            return rec(t[0],at),rec(t[1],at+size(t[0]))
        return rec(e.tree)
    def reachable(root):
        seen=set();work=[74];replacement=(physical[root,0],physical[root,1])
        while work:
            q=work.pop()
            if q==254 or q in seen:continue
            seen.add(q)
            for b in (0,1):work.append((replacement[b] if q==84 else physical[q,b])[2])
        return seen,replacement
    hist={};best=10**9;kept=[];tested=0;unsupported={};attempted=0
    choices=[(0,)*6]+[x for x in itertools.product(range(6),repeat=6) if x!=(0,)*6]
    for ch in choices:
        if time.monotonic()-started>args.seconds:break
        attempted+=1;t=candidate(ch)
        try:root=emit(t)
        except ValueError as ex:
            error=str(ex);unsupported[error]=unsupported.get(error,0)+1;continue
        seen,replacement=reachable(root);n=len(seen);tested+=1;hist[n]=hist.get(n,0)+1
        if n>best:continue
        if n<best:best=n;kept=[];print(json.dumps({'new_best_literal_count':n,'choice':ch,'tested':tested}),flush=True)
        if len(kept)>=4:continue
        name=f'pure-donor-head-{n}-{len(kept)}';rows=e.s.sites(t)
        raw=e.s.compact(rows);(HERE/(name+'.sites.json')).write_bytes(raw)
        tab=''.join(f'{q} {b} {w} {"R" if d==1 else "L"} {z}\n' for q in sorted(seen) for b in (0,1) for w,d,z in [replacement[b] if q==84 else physical[q,b]])
        (HERE/(name+'.native.tm')).write_bytes(tab.encode())
        kept.append({'name':name,'choice':ch,'states':n,'rows':2*n,'source_sha256':hashlib.sha256(raw).hexdigest(),'native_sha256':hashlib.sha256(tab.encode()).hexdigest()})
    out={'status':'BOUNDED_PURE_DONOR_HEAD_PERMUTATION_SEARCH_NOT_ACCEPTANCE','baseline_states':196,'pure_donor_subtrees':len(donors),'attempted':attempted,'tested':tested,'unsupported':unsupported,'all_permutations':6**6,'seconds':time.monotonic()-started,'histogram':hist,'best_literal_count':best,'best':kept,'new_physical_nodes_in_search_pool':nextid-max(q for q,b in e.T)-1,'candidates_are_unverified':True,'source_scope':'Independent bijections of three unrestricted parameters in each of six heads, unchanged tree shape, driver and guarded bundle.','required_acceptance':['formula AST substitution check','all source control edges','all symbolic primitive paths including interior decoder calls','exact startup and canonical frame']}
    (HERE/'pure-donor-heads-receipt.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True)
if __name__=='__main__':main()
