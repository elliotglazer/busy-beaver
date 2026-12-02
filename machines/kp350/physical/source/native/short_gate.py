"""Short equivalent conjunction; compare locally without overwriting KP431."""
import argparse
import json
import random
import native_kp as n

def split_w(t):
    def take_not(t):
        assert t[0]=="I" and t[2]==1
        return t[1]
    u=take_not(t)
    return u[1],take_not(u[2])

def collect(t):
    rows=[]
    for _ in range(14):
        f,t=split_w(t);rows.append(f)
    rows.append(t)
    return rows

def offset(t):
    if n.fresh_offset==4:return t
    if not isinstance(t,tuple):return t
    op,l,r=t
    if op=="+" and r==5:return (op,l,4)
    return (op,offset(l),offset(r))

def term(seed,aux):
    rows=[offset(f) for f in collect(n.axiom())]
    if hasattr(n,"transform_rows"):rows=n.transform_rows(rows)
    if not aux:del rows[5]
    if seed:random.Random(seed).shuffle(rows)
    z=1
    for f in reversed(rows):z=n.I(f,z)
    return n.N(z),rows

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--seed",type=int,default=0)
    p.add_argument("--layout",type=int,default=0)
    p.add_argument("--keep-aux-vacuity",action="store_true")
    args=p.parse_args()
    n.gate,rows=term(args.seed,args.keep_aux_vacuity)
    n.gateword=n.assemble(n.gate)
    n.symbolic(n.gateword,n.gate)
    raw,events,logic=n.compile_two(args.layout)
    wins,arms=n.replay(raw,events)
    boot=n.blank(raw)
    mask=n.live_arms(raw,arms,boot)
    out=n.here/("short-"+str(int(args.keep_aux_vacuity)))
    out.mkdir(exist_ok=True)
    best=json.loads((out/"receipt.json").read_text())["states"] if (out/"receipt.json").exists() else 9999
    for seed in range(5):
        table,proj=n.fold(raw,mask,seed)
        count=len(table.splitlines())//2
        if count>=best:continue
        final=n.read_table(table,count)
        n.squares(raw,final,proj,mask)
        q,h,t=n.startup(raw,boot)
        assert n.startup(final,boot)==(proj[q],h,t)
        bad=dict(final)
        w,m,s=bad[0,0];bad[0,0]=(1-w,m,s)
        try:n.squares(raw,bad,proj,mask)
        except AssertionError:pass
        else:raise AssertionError("corrupted write passed")
        best=count
        receipt=dict(states=count,sha256=n.digest(table),layout=args.layout,order=args.seed,
                     fold=seed,covered=len(mask),windows=wins,sites=len(events),raw=n.export(raw)[1],
                     startup=boot,rows=len(rows),gateOps=len(n.gateword),logicOps=logic)
        (out/"candidate.tm").write_bytes(table)
        for file,obj in [("receipt",receipt),("projection",dict(rows=sorted(mask),projection=proj)),
                         ("program",dict(gate=n.gate,word=n.gateword,clauses=rows))]:
            (out/(file+".json")).write_text(json.dumps(obj,separators=(",",":"))+"\n")
        print(receipt,flush=True)

