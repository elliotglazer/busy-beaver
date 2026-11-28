"""Rebuild the released tables and check their formula, transitions and saved projection."""
from context import *
from check_gate import check,reference,canonical,decode
from candidates import gate
from hull import make
from multicut import emit
from intake import ops
from replay_winner import squares,startup,read_table
from pathlib import Path
import json,sys

ROOT=Path(__file__).resolve().parent
def dump(x):return (json.dumps(x,indent=2)+'\n').encode()

def verify(stem,meta,write=False):
    from pack import fold as recursive_fold
    m=meta['mode'];ast=gate(m);word=assemble(ast)
    assert assemble(make('identity'))==ops[164:]
    from ports import D
    native,_=emit(ops[164:],[],[]);donor_data,donor_size=export(native)
    assert donor_size==192 and read_table(donor_data,192)==read_table((D/'zf192.tm').read_bytes(),192)
    symbolic(word,ast);assert check(m)
    # Reject the original unrestricted input as a proof of the new specification.
    assert canonical(decode(make('identity'),False),['h','d','output'])!=canonical(reference(m,False),['h','d','output'])
    prog={'ast':ast,'word':word};folder=ROOT/'results'
    raw,e=emit(word,meta['cuts'],meta['layout'])
    _,untrimmed=export(raw);windows,used=replay(raw,e);boot=blank(raw)
    mask=live_arms(raw,used,boot)
    assert (meta['raw'],meta['windows'],meta['sites'],meta['startup'],meta['covered'])==(untrimmed,windows,len(e),boot,len(mask))
    keep=141-sum(b-a for a,b,c,d in meta['cuts'])
    assert keep==meta['native_ops'] and meta['operations']==len(word)
    alg=recursive_fold if meta.get('packing')=='recursive' else fold
    data,proj=alg(raw,mask,meta['fold'])
    assert digest(data)==meta['sha256']
    cert={'rows':sorted(mask),'projection':proj}
    if write:
        folder.mkdir(exist_ok=True)
        (folder/(stem+'.tm')).write_bytes(data)
        (folder/(stem+'-certificate.json')).write_bytes(dump(cert))
        (folder/(stem+'-program.json')).write_bytes(dump(prog))
    assert (folder/(stem+'.tm')).read_bytes()==data
    saved=json.loads((folder/(stem+'-certificate.json')).read_bytes())
    assert {tuple(row) for row in saved['rows']}==mask
    projected={int(k):v for k,v in saved['projection'].items()}
    assert projected==proj
    assert json.loads((folder/(stem+'-program.json')).read_bytes())==json.loads(json.dumps(prog))
    n=meta['states'];assert len(data.splitlines())==2*n
    assert proj[0]==0 and proj[192]==n and {q for q,k in proj.items() if k==n}=={192}
    assert set(proj.values())==set(range(n+1))
    tab=read_table(data,n)
    squares(raw,tab,projected,mask)
    q,h,tape=startup(raw,boot)
    assert (q,h,len(tape))==(157,-121,186) and startup(tab,boot)==(proj[q],h,tape)
    bad=dict(tab);w,d,g=bad[0,0];bad[0,0]=1-w,d,g
    try:squares(raw,bad,proj,mask)
    except AssertionError:pass
    else:raise AssertionError('corrupt row passed')
    native={v for q,v in projected.items() if q<192}
    return dict(**meta,transition_rows=2*n,donor_id_classes=len(native),patch_only_classes=n-len(native),
                unedited_donor_rows=384,separate_and_aliased_labels=True,regenerated_bytes=True,corrupt_write_rejected=True)

if __name__=='__main__':
    manifest=json.loads((ROOT/'release.json').read_bytes())
    print(json.dumps({stem:verify(stem,m) for stem,m in manifest.items()},indent=2))
