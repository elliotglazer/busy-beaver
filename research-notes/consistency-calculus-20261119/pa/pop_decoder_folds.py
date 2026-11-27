"""All-tape decoder pair folds for the new automatic-pop command source."""
from pathlib import Path
import time,json,random,hashlib,argparse
from search_decoder import read,region_of,get_cases,passes,ENTRY
ROOT=Path(__file__).resolve().parent
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--table',default='return-pop-302.native.tm')
    ap.add_argument('--name',default='pop-decoder-fold')
    args=ap.parse_args()
    started=time.monotonic();T=read(ROOT/args.table);region=region_of(T);cases=get_cases(T,region)
    assert all(passes(T,c)for c in cases)
    rng=random.Random(197);rng.shuffle(cases);filters=cases[:24];attempts=full=pairs=0;success=[]
    for drop in sorted(region-{ENTRY}):
        for keep in sorted(region-{drop}):
            if time.monotonic()-started>90:break
            pairs+=1;rep=lambda q:keep if q==drop else q
            N={k:(w,d,rep(z))for k,(w,d,z)in T.items()if k[0]!=drop}
            alt=[list(dict.fromkeys((w,d,rep(z))for w,d,z in(T[keep,b],T[drop,b])))for b in(0,1)]
            for r0 in alt[0]:
                for r1 in alt[1]:
                    N[keep,0]=r0;N[keep,1]=r1;attempts+=1
                    if any(not passes(N,c)for c in filters):continue
                    full+=1;bad=next((c for c in cases if not passes(N,c)),None)
                    if bad is not None:filters.insert(0,bad);filters=filters[:96];continue
                    text=''.join(f'{q} {b} {w} {"R" if d==1 else "L"} {z}\n'for(q,b),(w,d,z)in sorted(N.items()))
                    name=f'{args.name}-195-{drop}-{keep}.native.tm';(ROOT/name).write_bytes(text.encode())
                    r={'drop':drop,'keep':keep,'file':name,'states':len(N)//2,'sha256':hashlib.sha256(text.encode()).hexdigest()};success.append(r);print(json.dumps(r),flush=True)
                if success:break
            if success:break
        if success or time.monotonic()-started>90:break
    out={'status':'BOUNDED_EXACT_DECODER_EQUIVALENCE_SEARCH','source_table':args.table,'cases':len(cases),'region_states':len(region),'pairs':pairs,'attempts':attempts,'full_checks':full,'seconds':time.monotonic()-started,'success':success,'scope':'All arbitrary-tape decoder cases of the input table. Independent full primitive and startup checks are required for any candidate.'}
    (ROOT/(args.name+'-receipt.json')).write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True)
if __name__=='__main__':main()
