"""Single bounded replay of reference binary ROM boundaries and CFG splices."""
import gzip
import json
from binary_register_backend import Compiler,H,HERE,e

def trace(table,state,head,ones,stop,limit=4000):
    for ticks in range(1,limit+1):
        q,bit=state,int(head in ones)
        w,d,state=table[q][bit]
        if w:
            ones.add(head)
        else:
            ones.discard(head)
        head+=d
        if state==stop or state==H:
            return state,head,ones,ticks
    raise AssertionError(('fuel',state,head))

def main():
    rr=json.loads((HERE/'horn-binary.json').read_text())
    n=rr['working_states']
    table=[[] for _ in range(n)]
    for row in gzip.decompress((HERE/'horn-reference.tm.gz').read_bytes()).splitlines():
        q,b,w,d,z=row.split()
        assert int(b)==len(table[int(q)])
        table[int(q)].append((int(w),1 if d==b'R' else -1,H if int(z)==n else int(z)))
    sites=json.loads((HERE/'horn-program.sites.json').read_text())
    cfg=e.s.graph_intervals(sites)
    enc=Compiler(cfg)
    mark=lambda i,rs:{j for j,b in enumerate(enc.initial_bits(i,rs)) if b}
    dispatch=rr['dispatch']
    s,head,tape,boot=trace(table,0,0,set(),dispatch)
    assert (s,head,tape)==(dispatch,0,mark(25,[2]+[0]*8))
    cases=0
    longest=0
    for i,(act,targets) in enumerate(cfg):
        kind=act[0]
        for v in ([0,2] if kind=='decrement' else [1]):
            regs=[1,0,2,1,0,0,2,1,1]
            if len(act)>1:
                regs[act[1]]=v
            tape=mark(i,regs)
            st,h,out,ticks=trace(table,dispatch,0,tape,dispatch)
            longest=max(longest,ticks)
            if kind=='halt':
                assert st==H
            else:
                dest=targets[int(kind=='decrement' and v>0)]
                if kind=='decrement' and v:
                    regs[act[1]]-=1
                if kind=='increment':
                    regs[act[1]]+=1
                assert (st,h,out)==(dispatch,0,mark(dest,regs)),(i,act,targets,v,h)
            cases+=1
    em=json.loads((HERE/'horn-source.json').read_text())['emitter']['leaf_occurrences']
    gate=e.sp.size(e.mac['Z'])
    def mapped(i):
        if i<=503:return i
        if i==2258:return 503+em
        if i>=3658:return 503+em+gate+(i-3658)
        raise AssertionError(('external edge to old removed interior',i))
    old=e.s.graph_intervals(e.rows)
    oldchecked=0
    for i,(act,ds) in enumerate(old):
        if 503<=i<3658:continue
        j=mapped(i)
        assert cfg[j]==[act,[mapped(v) for v in ds]],(i,j,old[i],cfg[j])
        oldchecked+=1
    out={'startup_steps':boot,'primitive_fixture_cases':cases,'longest_fixture_steps':longest,
         'unchanged_cfg_sites':oldchecked}
    (HERE/'horn-reference-audit.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out)

if __name__=='__main__':
    main()
