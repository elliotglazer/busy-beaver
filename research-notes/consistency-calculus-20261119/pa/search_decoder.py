"""Bounded exact decoder-quotient experiment; no Lean execution or arithmetic axioms changed."""
from pathlib import Path
import json,time,hashlib,argparse,random
ROOT=Path(__file__).resolve().parent
PA=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes\formula-encoding\pa196-backend\native196.tm')
ENTRY,START,HALT=84,74,254
def read(p):
    out={}
    for line in p.read_text().splitlines():
        if line.startswith('#'):continue
        q,b,w,d,t=line.split();out[int(q),int(b)]=(int(w),1 if d=='R' else -1,int(t))
    return out
def region_of(T):
    reached=set();work=[START]
    while work:
        q=work.pop()
        if q in (ENTRY,HALT) or q in reached:continue
        reached.add(q);work.extend(T[q,b][2] for b in (0,1))
    return {q for q,b in T if q not in reached and all(T[q,b][2]!=q for b in (0,1))}
def get_cases(T,region):
    work=[(ENTRY,0,{-1:1},{-1:1},0)];cases=[]
    while work:
        q,h,initial,current,t=work.pop()
        if q not in region:
            cases.append((q,h,initial,current,t));continue
        assert t<100,('loop',q,h,t)
        for b in ([current[h]] if h in current else (0,1)):
            old=initial if h in current else {**initial,h:b}
            w,d,n=T[q,b];new={**current,h:w}
            work.append((n,h+d,old,new,t+1))
    return cases
def passes(T,case,limit=130):
    goal,gh,initial,final,_=case;q,h=ENTRY,0;tape=initial.copy()
    for ticks in range(limit):
        if h not in tape or (q,tape[h]) not in T:return False
        w,d,q=T[q,tape[h]];tape[h]=w;h+=d
        if q==goal and h==gh and tape==final:return True
    return False
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--seconds',type=int,default=120);a=ap.parse_args()
    began=time.monotonic();T=read(PA);region=region_of(T);cases=get_cases(T,region)
    incoming=[(q,b,*row) for (q,b),row in T.items() if q not in region and row[2] in region]
    assert ENTRY in region and START not in region and {row[-1] for row in incoming}=={ENTRY}
    assert all(passes(T,c) for c in cases)
    # Small deterministic filter followed by all cases, adaptive counterexamples first.
    rng=random.Random(192);ordered=list(cases);rng.shuffle(ordered)
    filt=ordered[:24];attempts=full=0;success=[];tested_pairs=0
    for drop in sorted(region-{ENTRY}):
      for keep in sorted(region-{drop}):
        if time.monotonic()-began>a.seconds:break
        tested_pairs+=1
        rep=lambda q:keep if q==drop else q
        N={k:(w,d,rep(z)) for k,(w,d,z) in T.items() if k[0]!=drop}
        alternatives=[]
        for b in (0,1):
            alternatives.append(list(dict.fromkeys((w,d,rep(z)) for w,d,z in (T[keep,b],T[drop,b]))))
        for row0 in alternatives[0]:
          for row1 in alternatives[1]:
            N[keep,0]=row0;N[keep,1]=row1;attempts+=1
            bad=next((c for c in filt if not passes(N,c)),None)
            if bad is not None:continue
            full+=1
            bad=next((c for c in ordered if not passes(N,c)),None)
            if bad is not None:
                filt.insert(0,bad);filt=filt[:96];continue
            out='#! start 74\n'+''.join(f'{q} {b} {w} {"R" if d==1 else "L"} {z}\n' for (q,b),(w,d,z) in sorted(N.items()))
            name=f'pa195-{drop}-to-{keep}.native.tm';(ROOT/name).write_text(out)
            success.append({'drop':drop,'keep':keep,'table':name,'states':len(N)//2,'sha256':hashlib.sha256(out.encode()).hexdigest()})
            print(json.dumps({'success':success[-1]}),flush=True)
            break
          if success:break
        if success:break
      if success or time.monotonic()-began>a.seconds:break
    receipt={'baseline_sha256':hashlib.sha256(PA.read_bytes()).hexdigest(),'baseline_states':len(T)//2,'region_states':len(region),'incoming':incoming,'cases':len(cases),'old_max_steps':max(c[-1] for c in cases),'cases_max_fixed_cells':max(len(c[2]) for c in cases),'pairs':tested_pairs,'attempts':attempts,'full_checks':full,'seconds':time.monotonic()-began,'deadline':a.seconds,'success':success,'claim':'Exact finite decoder comparison only; conventional internal equivalence still requires compositional audit.'}
    (ROOT/'decoder-search-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt),flush=True)
if __name__=='__main__':main()
