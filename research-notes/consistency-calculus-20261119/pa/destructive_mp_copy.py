"""Replace successful MP's restoring copy by a destructive D-to-T loop."""
from pathlib import Path
import json,hashlib
from return_pop_probe import e,verify
from search_decoder import read
from remove_success_push import encode,cold
P=Path(__file__).resolve().parent

def startup(T):
    def run(U):
        q=74;h=0;t=set();hits=[]
        for i in range(58154):
            b=int(h in t)
            if(q,b)==(164,1):hits.append(i)
            w,d,q=U[q,b]
            if w:t.add(h)
            else:t.discard(h)
            h+=d
        return q,h,t,hits
    q,h,t,hits=run(T);oldq,oldh,oldt,_=run(e.T)
    assert(q,h,t)==(oldq,oldh,oldt)
    assert not hits
    return {'steps':58154,'exact_original_full_configuration':True,
            'state':q,'head':h,'ones':len(t),'changed_parent_visits':hits}

def main():
    base_rows=json.loads((P/'no-success-push-original.sites.json').read_text())
    old=e.sp.parse(base_rows)
    move=(('CD',4),(('CI',1),('CC',2)))
    assert e.sp.boundary(move)==(0,0,False)
    new=e.sp.apply_closed_splices(old,{(3773,3780):move})
    rows=e.sp.sites(new);assert len(rows)==3789
    cfg=e.sp.cfg_intervals(rows);assert cfg==e.sp.cfg_arithmetic(rows)
    oldcfg=e.sp.cfg_intervals(base_rows)
    def shift(i):
        if i<3773:return i
        if i<3780:
            assert i==3773,('Unexpected interior incoming edge',i)
            return 3773
        return i-4
    checked=0
    for i,(op,a,ds)in enumerate(oldcfg):
        if 3773<=i<3780:continue
        assert cfg[shift(i)]==(op,a,tuple(shift(d)for d in ds))
        assert tuple(rows[shift(i)][1:])==tuple(base_rows[i][1:])
        checked+=len(ds)
    assert cfg[3773:3776]==[('CD',4,(3776,3774)),('CI',1,(3775,)),('CC',None,(3773,))]
    T=read(P/'no-success-push-original-196.native.tm')
    assert T[164,1]==(1,1,114)
    # Both entries were obtained by symbol-preserving, right-moving paths in
    # the original physical table. The new loop combines a CD4 leaf and the
    # existing CI1/CC2 body. It changes no arithmetic runtime row.
    fresh=max(q for q,b in T)+1
    T[fresh,0]=(0,1,144);T[fresh,1]=(1,1,57);T[164,1]=(1,1,fresh)
    tab=encode(T);src=e.sp.compact(rows)
    (P/'destructive-mp-197.native.tm').write_bytes(tab)
    (P/'destructive-mp.sites.json').write_bytes(src)
    out={'status':'LITERAL_CANDIDATE_NOT_ACCEPTED','states':len(T)//2,
      'source_metrics':e.sp.metrics(new),'literal_file':'destructive-mp-197.native.tm',
      'literal_sha256':hashlib.sha256(tab).hexdigest(),'source_sha256':hashlib.sha256(src).hexdigest(),
      'surviving_source_edges_checked':checked,'new_loop_edges_checked':4,
      'new_loop_state':fresh,'symbolic_primitive_check':verify(T,rows),'cold_start':cold(T),
      'exact_startup':startup(T),
      'new_success_contract':'(t,w,d,h) with I(t,d+x)=h returns (d+x,w,0,0). Failure is unchanged.',
      'scope':'Physical candidate with exact source, primitive and startup checks. Command comparison is a conventional argument using pinned old runtime and numerical-calculus proofs; no kernel validation.'}
    (P/'destructive-mp-receipt.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out),flush=True)
if __name__=='__main__':main()
