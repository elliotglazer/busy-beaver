"""Bounded allocation of only the newly introduced destructive-loop state."""
from pathlib import Path
import json,time
from search_decoder import read,region_of,get_cases,passes
from remove_success_push import encode
from return_pop_probe import verify
P=Path(__file__).resolve().parent

def main():
    T=read(P/'destructive-mp-197.native.tm');drop=max(q for q,b in T)
    region=region_of(T);cases=get_cases(T,region)
    assert all(passes(T,c)for c in cases)
    hit={q:[]for q in region}
    for c in cases:
        q=84;h=0;tape=c[2].copy();seen=set()
        for _ in range(130):
            seen.add(q)
            w,d,q=T[q,tape[h]];tape[h]=w;h+=d
            if(q,h,tape)==(c[0],c[1],c[3]):break
        for q in seen&region:hit[q].append(c)
    started=time.monotonic();attempts=full=0;success=[];keeps=0;expired=False
    # First try the existing rows and pure donor rows. Then allow each side
    # to borrow any transition already used for that read symbol. This is
    # a finite allocator family, not an unrestricted synthesis claim.
    for expanded in(False,True):
        for keep in sorted(region-{drop,84}):
            keeps+=1;rep=lambda q:keep if q==drop else q
            N={k:(w,d,rep(z))for k,(w,d,z)in T.items()if k[0]!=drop}
            opts=[]
            for b in(0,1):
                seeds=[T[keep,b],T[drop,b]]
                if expanded:seeds += [row for (q,bb),row in T.items()if bb==b]
                opts.append(list(dict.fromkeys((w,d,rep(z))for w,d,z in seeds)))
            filters=[]
            # Include contexts for the new loop and the allocated state's
            # old uses before checking the entire decoder case collection.
            for group in(hit[drop],hit[keep]):
                filters.extend(group[:2]+group[-2:])
            for row0 in opts[0]:
                for row1 in opts[1]:
                    if attempts%128==0 and time.monotonic()-started>60:
                        expired=True;break
                    N[keep,0]=row0;N[keep,1]=row1;attempts+=1
                    if any(not passes(N,c)for c in filters):continue
                    full+=1;bad=next((c for c in cases if not passes(N,c)),None)
                    if bad is not None:
                        filters.insert(0,bad);filters=filters[:32];continue
                    rows=json.loads((P/'destructive-mp.sites.json').read_text())
                    result=verify(N,rows)
                    record={'keep':keep,'rows':[row0,row1],'full_symbolic_primitives':result}
                    if result['status']=='PASS':
                        name=f'destructive-mp-196-keep{keep}.native.tm'
                        (P/name).write_bytes(encode(N));record['file']=name
                    success.append(record);print(json.dumps(record),flush=True)
                    break
                if success or expired:break
            if success or expired:break
        if success or expired:break
    out={'status':'BOUNDED_NEW_LOOP_ALLOCATION','new_state':drop,'input_states':197,
      'cases':len(cases),'attempts':attempts,'full_decoder_checks':full,
      'keeps_visited_across_passes':keeps,'seconds':time.monotonic()-started,
      'deadline_seconds':60,'deadline_reached':expired,'expanded_existing_row_family_started':expanded,
      'success':success,'scope':'Only allocate the new loop into an existing decoder state. Existing transition rows are candidate replacements. No broader state-pair fold search.'}
    (P/'destructive-loop-allocation.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out),flush=True)
if __name__=='__main__':main()
