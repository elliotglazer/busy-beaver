from pathlib import Path
import json
root=Path(__file__).resolve().parent
ns={'__file__':str(root/'warm_repair.py')};exec((root/'warm_repair.py').read_text(encoding='utf-8-sig').split('q=h=0;tape=set()')[0],ns)
globals().update({k:ns[k] for k in ['base','ENTRY','symbol_bits','inputs','region']})
cold=set();q=h=0;tape=set()
for tick in range(44442):
    if q==206:break
    if q==ENTRY:cold.add(symbol_bits([int(h+j in tape) for j in range(49)]))
    b=int(h in tape);w,d,q=base[q,b]
    if w:tape.add(h)
    else:tape.discard(h)
    h+=d
out={}
for k in range(1,51):
    wm={bs%2**k for bs,n in inputs if n>=k}
    short={bs%2**n for bs,n in inputs if n<k}
    unknown={n:{bs for bs,k0 in inputs if n==k0} for n in set(n for _,n in inputs) if n<k}
    out[k]=sum(1 for bs in cold if bs%2**k not in wm and all(bs%2**n not in vals for n,vals in unknown.items()))
print('cold',len(cold),out)
(root/'cold-prefix-separation.json').write_text(json.dumps({'distinct_cold_entries':len(cold),'no_compatible_warm_prefix':out},indent=2))

