"""Delete the MP success zero-push and check its direct physical edge edit."""
from pathlib import Path
import sys,json,hashlib
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from return_pop_probe import e,verify
from search_decoder import read

def encode(T):
    return ''.join(f'{q} {b} {w} {"R" if d==1 else "L"} {z}\n'
                   for (q,b),(w,d,z) in sorted(T.items())).encode()

def cold(T,limit=120000):
    q=74;head=0;tape=set()
    for step in range(limit):
        if q==254:return {'halt':step,'head':head,'ones':len(tape)}
        w,d,q=T[q,int(head in tape)]
        if w:tape.add(head)
        else:tape.discard(head)
        head+=d
    if q==254:return {'halt':limit,'head':head,'ones':len(tape)}
    return {'bounded_steps':limit,'state':q,'head':head,'ones':len(tape)}

def build(pop_return):
    base_rows=(json.loads((ROOT/'return-pop-302.sites.json').read_text())if pop_return else e.rows)
    base=e.sp.parse(base_rows);T=(read(ROOT/'return-pop-302.native.tm')if pop_return else dict(e.T))
    tag='no-success-push-pop'if pop_return else'no-success-push-original'
    new=e.sp.apply_closed_splices(base,{(3773,3792):None})
    rows=e.sp.sites(new);assert len(rows)==len(base_rows)-19
    oldg=e.sp.cfg_intervals(base_rows);newg=e.sp.cfg_intervals(rows)
    assert newg==e.sp.cfg_arithmetic(rows)
    def remap(i):
        if i<3773:return i
        if i<3792:
            assert i==3773,('Unexpected interior edge into deleted push',i)
            return 3773
        return i-19
    checked=0
    for i,(o,a,dests) in enumerate(oldg):
        if 3773<=i<3792:continue
        j=remap(i)
        assert tuple(rows[j][1:])==tuple(base_rows[i][1:])
        assert newg[j]==(o,a,tuple(remap(d)for d in dests)),(i,j,newg[j],dests)
        checked+=len(dests)
    out={'status':'SOURCE_DELETION_VERIFIED_LITERAL_COMPILATION_PENDING','pop_return':pop_return,
         'deleted_span':[3773,3792],'source_metrics':e.sp.metrics(new),
         'surviving_control_edges_checked':checked,
         'changed_semantics':('Success MP now pops the old stack instead of pushing and consuming zero. Failure MP is unchanged from return-pop-302.'if pop_return else'Success MP preserves the old stack instead of pushing zero. The CC3 return and all other command semantics are unchanged.')}
    raw=e.sp.compact(rows);(ROOT/(tag+'.sites.json')).write_bytes(raw)
    out['source_sha256']=hashlib.sha256(raw).hexdigest()
    # This parent is exclusive to the changed source context. Its old right
    # child selected (push, copy); replacing it by copy deletes one source bit.
    groups,paths=e.b.decoder_map(e.T,e.tree)
    assert paths[164]==['10101011']
    assert T[164,1]==(1,1,98)
    candidate=dict(T);candidate[164,1]=(1,1,114)
    tab=encode(candidate);name=tag+'-196.native.tm'
    (ROOT/name).write_bytes(tab)
    out.update(literal_file=name,states=len(candidate)//2,transition_rows=len(candidate),
               literal_sha256=hashlib.sha256(tab).hexdigest(),
               physical_edit={'state':164,'read':1,'old_target':98,'new_target':114},
               symbolic_primitive_check=verify(candidate,rows),cold_start=cold(candidate))
    out['status']='LITERAL_CANDIDATE_NOT_ACCEPTED'
    (ROOT/(tag+'-receipt.json')).write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out),flush=True)
def main():
    build(False)
    build(True)
if __name__=='__main__':main()
