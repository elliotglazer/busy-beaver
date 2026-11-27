"""Eliminate one decoder state with one incoming edge by rerouting that edge."""
from search_decoder import *
def main():
    began=time.monotonic();T=read(PA);region=region_of(T);cases=get_cases(T,region)
    rng=random.Random(207);ordered=list(cases);rng.shuffle(ordered);filt=ordered[:24]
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
            if any(not passes(N,c) for c in filt):continue
            full+=1;bad=next((c for c in ordered if not passes(N,c)),None)
            if bad is not None:filt.insert(0,bad);filt=filt[:96];continue
            out='#! start 74\n'+''.join(f'{q} {b} {w} {"R" if d==1 else "L"} {z}\n' for (q,b),(w,d,z) in sorted(N.items()))
            name=f'pa195-reroute-{drop}-{target}.native.tm';(ROOT/name).write_text(out)
            success.append({'drop':drop,'key':key,'row':N[key],'table':name,'states':len(N)//2,'sha256':hashlib.sha256(out.encode()).hexdigest()})
            print(json.dumps({'success':success[-1]}),flush=True)
            break
        if success:break
       if success:break
      if success:break
    result={'baseline_sha256':hashlib.sha256(PA.read_bytes()).hexdigest(),'region_states':len(region),'eligible_drops':drops,'exhaustive_cases':len(cases),'attempts':attempts,'full_checks':full,'seconds':time.monotonic()-began,'success':success,'scope':'All states with a unique decoder incoming edge, all one-row rewirings into surviving states, writes and directions; exact finite decoder comparison.'}
    (ROOT/'reroute-search-receipt.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)
if __name__=='__main__':main()
