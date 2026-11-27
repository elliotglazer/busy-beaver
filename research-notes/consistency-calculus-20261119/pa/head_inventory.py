"""Inventory exact emitted heads and their exclusive source decoder roles."""
from pathlib import Path
import json,itertools
from return_pop_probe import e
P=Path(__file__).resolve().parent
SPANS=[('saved_top_and_generalization',50,131),('H_offset',131,145),('rho8_with_D_offset',145,503),('D_offset_subblock',224,238),('H1',503,786),('H2',786,1085),('H3',1085,1381),('H4',1381,1677),('H5',1677,1908),('H6',1908,2258),('gate',2258,3658),('gate_guard_and_cache_reset',3658,3693)]
def main():
    groups,prefixes=e.b.decoder_map(e.T,e.tree)
    ranges={}
    for i,(p,_,_)in enumerate(e.rows):
        for k in range(len(p)+1):
            q=p[:k]
            if q not in ranges:ranges[q]=[i,i+1]
            else:ranges[q][1]=i+1
    out=[]
    for name,lo,hi in SPANS:
        inside={q for q,ps in prefixes.items()if all(lo<=ranges[p][0]and ranges[p][1]<=hi for p in ps)}
        touched={q for q,ps in prefixes.items()if any(lo<=ranges[p][0]and ranges[p][1]<=hi for p in ps)}
        out.append({'name':name,'source_interval':[lo,hi],'instruction_occurrences':hi-lo,
          'exclusive_source_decoder_states':sorted(inside),'exclusive_count':len(inside),'all_touched_source_decoder_states':len(touched)})
    (P/'head-inventory.json').write_text(json.dumps({'rows':out,'scope':'Exclusive source decoder roles are not freely removable physical states. Shared ancestors, runtime entries and initialization still require full compilation.'},indent=2)+'\n')
    print(json.dumps(out))
    print('gate_tokens',e.tokenize(e.tree,2258,3658))
if __name__=='__main__':main()
