"""Price a propositionally equivalent gate after exchanging its two vacuities."""
from pathlib import Path
import json,hashlib
from return_pop_probe import e,verify
from frozen_context_compile import compile_source
from remove_success_push import encode,cold
P=Path(__file__).resolve().parent

def repair_zero_runs(tree):
    baseline=e.sp.cfg_intervals(e.sp.sites(tree));beam=[(tree,[])];seen={tree}
    def at(t,p):
        for b in p:t=t[int(b)]
        return t
    def replace(t,p,v):
        if not p:return v
        b=int(p[0]);q=list(t);q[b]=replace(q[b],p[1:],v);return tuple(q)
    for depth in range(5):
        nxt=[]
        for t,history in beam:
            bad=next((p for p,_,_ in e.sp.sites(t)if '0000000'in p),None)
            if bad is None:
                assert e.sp.cfg_intervals(e.sp.sites(t))==baseline
                return t,history
            for i in range(len(bad)):
                p=bad[:i];q=at(t,p)
                if e.sp.leaf(q)or e.sp.leaf(q[0]):continue
                (a,b),c=q
                if any(e.sp.boundary(x)!=(0,0,False)for x in(a,b,c)):continue
                z=replace(t,p,(a,(b,c)))
                if z in seen:continue
                seen.add(z);nxt.append((z,history+[p]))
        if not nxt:break
        beam=sorted(nxt,key=lambda v:(e.sp.metrics(v[0])['maximum_zero_run'],e.sp.metrics(v[0])['dag_nodes']))[:40]
    raise ValueError('No bounded closed rotation repaired the new zero run')

def main():
    edits={}
    for op,lo,hi in e.tokenize(e.tree,2258,2746):
        if op=='E':edits[hi-3,hi]=('CI',1)
        elif op=='R':edits[hi-1,hi]=e.sp.serial([('CI',1)]*3)
    assert len(edits)==4
    new=e.sp.apply_closed_splices(e.tree,edits)
    unrotated_metrics=e.sp.metrics(new)
    new,rotations=repair_zero_runs(new)
    rows=e.sp.sites(new)
    assert len(rows)==3812
    ast,_=e.parse(new,2258,3658)
    I,R,Q,E,N=e.I,e.R,e.Q,e.E,e.Nn
    eq=I(E('a','b'),Q('c',E('a','b')))
    mem=I(R('a','b'),Q('c',R('a','b')))
    expected=N(I(mem,I(eq,e.qgate('a','b','c'))))
    assert ast[0][0]==expected and len(ast)==1
    assert e.sp.cfg_intervals(rows)==e.sp.cfg_arithmetic(rows)
    T=compile_source(new);raw=encode(T);src=e.sp.compact(rows)
    name=f'gate-vacuity-exchange-{len(T)//2}.native.tm'
    (P/name).write_bytes(raw);(P/'gate-vacuity-exchange.sites.json').write_bytes(src)
    # Independent finite blank comparison at the old canonical-entry time.
    def run(U):
        q=74;h=0;t=set()
        for i in range(58154):
            if q==254:return {'halt':i}
            w,d,q=U[q,int(h in t)]
            if w:t.add(h)
            else:t.discard(h)
            h+=d
        return q,h,t
    old=run(e.T);actual=run(T)
    startup={'exact_old_full_frame':actual==old}
    if isinstance(actual,dict):startup.update(actual)
    else:startup.update(state=actual[0],head=actual[1],ones=len(actual[2]))
    out={'status':'EQUIVALENT_GATE_CANDIDATE_NOT_ACCEPTED','states':len(T)//2,
      'source_metrics':e.sp.metrics(new),'literal_file':name,
      'literal_sha256':hashlib.sha256(raw).hexdigest(),'source_sha256':hashlib.sha256(src).hexdigest(),
      'logical_change':'N(I(eqVac,I(memVac,Q))) becomes N(I(memVac,I(eqVac,Q))). The same guard is retained.',
      'unrotated_metrics':unrotated_metrics,'closed_right_rotations':rotations,
      'changed_tag_macros':[[a,b]for a,b in edits],
      'symbolic_primitive_check':verify(T,rows),'startup':startup}
    (P/'gate-vacuity-exchange-receipt.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
if __name__=='__main__':main()
