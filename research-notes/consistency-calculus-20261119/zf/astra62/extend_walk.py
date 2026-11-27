from pathlib import Path
import json
root=Path(__file__).resolve().parent
deck=json.loads((root/'zf-walk-deck.json').read_text())
for steps in [5,13]:
    new=[];counts={}
    for qs,hs,ls,us,qe,he,le,ue,left,right in deck['cases']:
        bs=le|(ue<<32);q=qe;h=he;extra=0;n=deck['n'];hi=min(right,49)
        for _ in range(steps):
            if not left<=h<hi or q>=n:break
            b=(bs>>h)&1;act=deck['table'][2*q+b]
            if b!=((act>>1)&1):bs^=1<<h
            h+=1 if act&1 else -1;q=act>>2;extra+=1
        counts[extra]=counts.get(extra,0)+1
        new.append([qs,hs,ls,us,q,h,bs&0xffffffff,bs>>32,left,right])
    path=root/f'zf-walk-extend-{steps}.json';path.write_text(json.dumps({**deck,'cases':new},separators=(',',':')))
    print(steps,counts)

