"""Exact finite blank startup and complete source returns, not a nonhalting proof."""
from pathlib import Path
import argparse,hashlib,json,time
import independent_replay194 as r

ROOT=Path(__file__).resolve().parent

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--table',required=True);ap.add_argument('--sites',required=True)
    ap.add_argument('--output',required=True);ap.add_argument('--cap',type=int,default=1000000)
    ap.add_argument('--min-gap',type=int,default=55)
    args=ap.parse_args();assert 0<args.cap<=2000000
    table_path=ROOT/args.table;source_path=ROOT/args.sites
    r.SITES=json.loads(source_path.read_bytes());r.PC={p:i for i,(p,_,_) in enumerate(r.SITES)}
    r.DEPTH=max(map(len,r.PC));r.TABLE,r.INDEX,r.START=r.read_table(table_path)
    r.HALT=r.INDEX['halt'];r.ENTRY=r.INDEX['d:0']
    first=(40,r.CENTER-1,r.CENTER-1+32,[-1,0,0,2,0,0,0,0,0],[0]*12)
    first_config=(r.ENTRY,first[1],r.encode(first));q,h,bits=r.START,r.CENTER,0
    started=time.perf_counter();found=None
    for tick in range(1,args.cap+1):
        assert q<r.HALT and 0<h<8192,('premature blank halt/head escape',tick,q,h)
        mask=1<<h;b=1 if bits&mask else 0;w,d,q=r.TABLE[2*q+b]
        bits=bits|mask if w else bits&~mask;h+=d
        if (q,h,bits)==first_config:found=tick;break
    assert found is not None,'blank did not reach the required first AX configuration'
    frame=first;records=[];extra=0;first_margin=None
    for count in range(1,301):
        steps,frame,(q,h,bits)=r.complete(frame,(q,h,bits))
        assert frame is not None,('unexpected source halt',count)
        extra+=steps
        if first_margin is None and frame[2]-frame[1]>=max(r.DEPTH+11,args.min_gap):
            first_margin={'source_steps':count,'literal_steps':found+extra,'pc':frame[0],
                          'head':frame[1]-r.CENTER,'gap':frame[2]-frame[1],
                          'registers':frame[3],'spares':frame[4]}
        if count in (1,50,100,200,300):records.append({'source_steps':count,'literal_steps':found+extra,'pc':frame[0]})
    assert first_margin is not None,'never acquired sufficient uniform margin'
    result={'states':r.HALT,'first_AX_literal_step':found,'complete_source_returns':300,'required_gap':max(r.DEPTH+11,args.min_gap),
            'safe_margin':first_margin,'snapshots':records,'elapsed_seconds':time.perf_counter()-started,
            'sha256':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (table_path,source_path,Path(__file__))},
            'scope':'finite exact blank startup and complete-tape source returns; not an unbounded correctness proof'}
    (ROOT/args.output).write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))

if __name__=='__main__':main()
