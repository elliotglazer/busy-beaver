"""Implement the same single factor swap by changing only four tag tails."""
from pathlib import Path
import hashlib
import json
import price_swap as z

e=z.e
inc=('CI',1)
three=e.sp.serial([inc]*3)
edits={(2337,2340):inc,(2419,2422):inc,(2583,2584):three,(2663,2664):three}

def main():
    for (lo,hi),_ in edits.items():assert all(x==inc for x in e.flat(e.tree)[lo:hi])
    tree=e.sp.apply_closed_splices(e.tree,edits)
    tokens=e.postfix(z.vac)+e.postfix(z.delta)
    expected=z.base_word[:z.lo]+sum((e.flat(e.mac[t])for t in tokens),())+z.base_word[z.hi:]
    assert e.flat(tree)==expected
    rows=e.s.sites(tree);cfg=e.s.graph_intervals(rows)
    assert cfg==e.s.graph_arithmetic(rows)[0]
    canonical=e.sp.apply_closed_splices(e.tree,{(z.lo,z.hi):e.sp.serial([e.mac[t]for t in tokens])})
    assert cfg==e.s.graph_intervals(e.s.sites(canonical))
    parsed,_=e.parse(tree,2258,3658)
    assert len(parsed)==1 and parsed[0][0]==z.new_bundle
    outside=list(range(z.lo))+list(range(z.hi,len(rows)))
    assert all(rows[i][1:]==z.base_rows[i][1:]and cfg[i]==z.base_cfg[i]for i in outside)
    changed_paths=[i for i in outside if rows[i][0]!=z.base_rows[i][0]]
    raw=e.s.compact(rows)
    p=z.HERE/'counter-swap.sites.json';p.write_bytes(raw)
    report={'status':'EXACT_COUNTER_SWAP_SOURCE_PASS','source':str(p),
      'source_sha256':hashlib.sha256(raw).hexdigest(),'metrics':e.s.metrics(tree),
      'edits':[{'interval':list(k),'new_increments':e.sp.size(v)}for k,v in edits.items()],
      'outside_instructions_checked':len(outside),'whole_word_matches_swapped_factors':True,
      'outside_paths_changed':changed_paths,
      'AST_verified':True,'full_CFG_verified':True,
      'bad_CI1_sites':[i for i,(p,o,a)in enumerate(rows)if o=='CI'and a==1 and p.endswith('000000')],
      'scope':'One exact original-PA196 EqVac/MemVac swap. No physical allocation.'}
    (z.HERE/'counter-swap-result.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))
    opt=z.optimize(tree,z.lo,z.hi,tokens,width=1,zero_bound=6)
    rr=e.s.sites(opt)
    gg=e.s.graph_intervals(rr)
    assert e.flat(opt)==expected and gg==cfg==e.s.graph_arithmetic(rr)[0]
    aa,_=e.parse(opt,2258,3658)
    assert len(aa)==1 and aa[0][0]==z.new_bundle
    out=e.s.compact(rr)
    (z.HERE/'counter-swap-layout.sites.json').write_bytes(out)
    layout={'status':'EXACT_SWAP_BOUNDED_LAYOUT_PASS','source_sha256':hashlib.sha256(out).hexdigest(),
      'metrics':e.s.metrics(opt),'whole_word_and_CFG_preserved':True,
      'bad_CI1_sites':[i for i,(p,o,a)in enumerate(rr)if o=='CI'and a==1 and p.endswith('000000')],
      'scope':'One width1 layout of same EqVac/MemVac swap. No allocation.'}
    (z.HERE/'layout-result.json').write_text(json.dumps(layout,indent=2)+'\n')
    print(json.dumps(layout))

if __name__=='__main__':main()
