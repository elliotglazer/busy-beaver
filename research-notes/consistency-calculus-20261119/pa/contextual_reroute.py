"""Single incoming edge elimination, using all symbolic interior contexts."""
from contextual_fold import *

def main():
    began=time.monotonic();T=read(PA);region=region_of(T);cases,info=collect(T,region)
    rng=random.Random(207);rng.shuffle(cases);filters=cases[:24]
    incoming={q:[] for q in region}
    for k,v in T.items():
        if v[2] in incoming:incoming[v[2]].append(k)
    drops=[q for q in sorted(region-{ENTRY}) if len(incoming[q])==1 and incoming[q][0][0] in region]
    attempts=full=0;success=[]
    for drop in drops:
      key=incoming[drop][0];N={k:v for k,v in T.items() if k[0]!=drop}
      for target in sorted({q for q,b in T}-{drop}):
       for write in (0,1):
        for direction in (-1,1):
            N[key]=(write,direction,target);attempts+=1
            if any(not passes(N,c) for c in filters):continue
            full+=1;bad=next((c for c in cases if not passes(N,c)),None)
            if bad is not None:filters.insert(0,bad);filters=filters[:96];continue
            raw='#! start 74\n'+''.join(f'{q} {b} {w} {"R" if d==1 else "L"} {z}\n' for (q,b),(w,d,z) in sorted(N.items()))
            name=f'contextual-pa195-reroute-{drop}-{target}.native.tm';(ROOT/name).write_text(raw)
            success.append(dict(drop=drop,key=key,row=N[key],table=name,states=len(N)//2,sha256=hashlib.sha256(raw.encode()).hexdigest()))
            break
        if success:break
       if success:break
      if success:break
    result={**info,'baseline_sha256':hashlib.sha256(PA.read_bytes()).hexdigest(),'region_states':len(region),'eligible_drop_count':len(drops),'attempts':attempts,'full_checks':full,'seconds':time.monotonic()-began,'success':success,'scope':'All decoder states with a unique incoming edge; every replacement target/write/direction checked against full-primitive interior contexts and startup.'}
    (ROOT/'contextual-reroute.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)
if __name__=='__main__':main()
