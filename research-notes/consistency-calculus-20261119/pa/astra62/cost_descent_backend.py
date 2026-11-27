"""Diagnostic allocation only. The old scheduler/MP is not a descent checker."""
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from return_pop_probe import e
from frozen_context_compile import compile_source

def main():
    sites=json.loads((HERE/'descent-layout.sites.json').read_text())
    tree=e.sp.parse(sites)
    scopes=[('emitter_only',tree)]
    for lo,hi in [(50,3658),(145,3658),(503,3658)]:
        scopes.append((f'legacy_driver_replace_{lo}_{hi}',
                       e.sp.apply_closed_splices(e.tree,{(lo,hi):tree})))
    records=[]
    native_decoder=set(e.b.decoder_map(e.T,e.tree)[0])
    for name,t in [('old_positive_control',e.tree)]+scopes:
        info=dict(name=name,metrics=e.s.metrics(t))
        actual_nodes=e.sp.nodes(t)
        info['distinct_leaves']=len([v for v in actual_nodes if e.sp.leaf(v)])
        info['internal_source_nodes']=len(actual_nodes)-info['distinct_leaves']
        try:
            table=compile_source(t)
            info['literal_graph_states']=len(table)//2
            info['new_labels']=len({q for q,_ in table if (q,0) not in e.T})
        except (ValueError,KeyError) as error:
            info['allocation_obstacle']=str(error)
        records.append(info)
    receipt={'status':'partial code layout only','baseline_source_mapped_labels':len(native_decoder),
             'baseline_other_labels':len(e.T)//2-len(native_decoder),'records':records}
    (HERE/'descent-backend.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))

if __name__=='__main__':
    main()
