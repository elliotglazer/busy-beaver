"""Search decoder row folds against every full-primitive interior context.

The symbolic baseline run covers arbitrary register values and gap n. Contexts
contain only cells fixed independently of those parameters. A candidate may not
read an unspecified cell. This checker is a finite research certificate only.
"""
from pathlib import Path
import sys,json,time,hashlib,argparse,random
ROOT=Path(__file__).resolve().parent
OLD=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes')
sys.path.insert(0,str(OLD/'formula-encoding'/'pa196-backend'))
import baseline as pa
import runtime_footprint as rt
from search_decoder import read,region_of,PA,ENTRY,START,HALT

def fixed_cells(state,limit=140):
    q,onl,L,R=state
    assert q==ENTRY and not onl
    tape={}
    def side(xs,at,direction,left=False):
        for token in xs:
            if token[0]=='b':
                tape[at]=token[1];at+=direction
            elif token[0]=='r':
                _,bit,a,c=token
                if c<0:break
                for _ in range(min(c,limit)):
                    tape[at]=bit;at+=direction
                if a or c>limit:break
            else:break
        else:
            if left:
                for _ in range(limit):tape[at]=0;at+=direction
    side(L,-1,-1,True);side(R,0,1)
    return tape

def baseline_case(T,region,tape,origin):
    q,h=ENTRY,0;now=tape.copy();seen=set();used=[]
    for tick in range(130):
        if tick and q not in region:
            return (q,h,tape,now,tick,frozenset(used),origin)
        assert h in now,('unknown baseline cell',origin,q,h)
        assert (q,h,tuple(sorted(now.items()))) not in seen,('baseline loop',origin)
        seen.add((q,h,tuple(sorted(now.items()))));used.append(q)
        w,d,q=T[q,now[h]];now[h]=w;h+=d
    raise AssertionError(('baseline decoder fuel',origin))

def collect(T,region):
    assert {row[2] for (q,b),row in T.items() if q not in region and row[2] in region}=={ENTRY}
    box=json.loads((pa.HERE/'native-box-protected-rows.json').read_text())
    assert not ({r['q'] for r in box['rows']}&region)
    pa.T=T;cfg=pa.s.graph_intervals(pa.rows);frames={};interiors=0;checked=0;maxtick=0
    def add(tape,origin):
        key=tuple(sorted(tape.items()))
        if key not in frames:frames[key]=baseline_case(T,region,tape,origin)
    for i,(path,op,arg) in enumerate(pa.rows):
      for branch in ([True,False] if op=='CD' else [None]):
        br=(rt.physical[arg],branch) if branch is not None else None
        effect=('inc',rt.physical[arg]) if op=='CI' else ('dec',rt.physical[arg]) if op=='CD' and branch is False else ('none',)
        targets=[]
        if op!='CH':
            dest=pa.rows[cfg[i][1][0 if branch is not False else 1]][0]
            targets=[rt.norm(tuple(rt.BIT(int(x)) for x in dest)+(rt.RUN(0,1,48+extra-len(dest)),rt.BIT(1),rt.BOX(('plain',effect)))) for extra in range(5)]
        state=(ENTRY,False,(rt.BIT(1),),tuple(rt.BIT(int(x)) for x in path)+(rt.RUN(0,1,48-len(path)),rt.BIT(1),rt.BOX(rt.NONE)))
        moved=False;entered=False
        for tick in range(3000):
            if moved and op=='CH' and state[0]==HALT:break
            if moved and state[:2]==(ENTRY,False) and rt.normL(state[2])==rt.normL((rt.BIT(1),)) and rt.norm(state[3]) in targets:break
            if state[0] not in region:entered=False
            if state[:2]==(ENTRY,False) and not entered:
                add(fixed_cells(state),('primitive',i,branch,tick))
                if tick:interiors+=1
                entered=True
            rows=[];state,m=rt.step(state,br,rows);moved|=m
        else:raise AssertionError(('primitive fuel',i,branch))
        checked+=1;maxtick=max(maxtick,tick)
    symbolic_count=len(frames)
    q,h=START,0;tape=set();startup_entries=0
    for tick in range(58155):
        if q==ENTRY:
            # Startup is concrete; 140 cells each side cover the bounded decoder.
            add({x:int(h+x in tape) for x in range(-140,141)},('startup',tick))
            startup_entries+=1
        if tick==58154:break
        w,d,q=T[q,int(h in tape)]
        if w:tape.add(h)
        else:tape.discard(h)
        h+=d
    right=[1]+[0]*47+[1]
    for value in [0,0,0,0,0,0,2,0,0]+[1]*26:right += [0]+[1]*(value+1)
    target={-1}|{i for i,bit in enumerate(right) if bit}
    assert q==ENTRY and h==-2 and {i-h for i in tape}==target
    return list(frames.values()),dict(primitive_cases=checked,interior_entries=interiors,primitive_max_symbolic_steps=maxtick,symbolic_unique_frames=symbolic_count,startup_entries=startup_entries,all_unique_frames=len(frames))

def passes(T,case,limit=160):
    goal,gh,initial,final,_,_,_=case;q,h=ENTRY,0;tape=initial.copy()
    for ticks in range(limit):
        if h not in tape or (q,tape[h]) not in T:return False
        w,d,q=T[q,tape[h]];tape[h]=w;h+=d
        if q==goal and h==gh and tape==final:return True
    return False

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--seconds',type=int,default=180);ap.add_argument('--collect-only',action='store_true');args=ap.parse_args()
    began=time.monotonic();T=read(PA);region=region_of(T)
    cases,info=collect(T,region)
    assert all(passes(T,c) for c in cases)
    info.update(baseline_sha256=hashlib.sha256(PA.read_bytes()).hexdigest(),region_states=len(region),max_baseline_decoder_steps=max(c[4] for c in cases))
    print(json.dumps({'collected':info}),flush=True)
    (ROOT/'contextual-collection.json').write_text(json.dumps(info,indent=2)+'\n')
    if args.collect_only:return
    rng=random.Random(192);rng.shuffle(cases);filters=cases[:24];attempts=full=0;success=[];pairs=0
    affected={q:[c for c in cases if q in c[5]] for q in region}
    for drop in sorted(region-{ENTRY}):
      for keep in sorted(region-{drop}):
        if time.monotonic()-began>args.seconds:break
        pairs+=1;rep=lambda q:keep if q==drop else q
        N={k:(w,d,rep(z)) for k,(w,d,z) in T.items() if k[0]!=drop}
        alternatives=[list(dict.fromkeys((w,d,rep(z)) for w,d,z in (T[keep,b],T[drop,b]))) for b in (0,1)]
        for row0 in alternatives[0]:
          for row1 in alternatives[1]:
            N[keep,0]=row0;N[keep,1]=row1;attempts+=1
            bad=next((c for c in filters if not passes(N,c)),None)
            if bad is not None:continue
            full+=1
            trials=affected[drop]+affected[keep]
            bad=next((c for c in trials if not passes(N,c)),None)
            if bad is not None:
                filters.insert(0,bad);filters=filters[:64];continue
            assert all(passes(N,c) for c in cases)
            raw='#! start 74\n'+''.join(f'{q} {b} {w} {"R" if d==1 else "L"} {z}\n' for (q,b),(w,d,z) in sorted(N.items()))
            name=f'contextual-pa195-{drop}-to-{keep}.native.tm';(ROOT/name).write_text(raw)
            success.append(dict(drop=drop,keep=keep,row0=row0,row1=row1,table=name,states=len(N)//2,sha256=hashlib.sha256(raw.encode()).hexdigest()))
            print(json.dumps({'success':success[-1]}),flush=True);break
          if success:break
        if success:break
      if success or time.monotonic()-began>args.seconds:break
    report={**info,'pairs':pairs,'attempts':attempts,'full_checks':full,'seconds':time.monotonic()-began,'success':success,'scope':'All full-primitive interior decoder contexts and exact blank startup; finite fixed-bit comparison with unknown-cell rejection. Whole primitive replay and independent review still required.'}
    (ROOT/'contextual-search.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
if __name__=='__main__':main()
