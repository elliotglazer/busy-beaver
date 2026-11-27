"""PA196 split gate. Clean two invalid stack items before returning to fetch."""
from pathlib import Path
import hashlib
import json
import sys
import argparse

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from return_pop_probe import e,verify
from frozen_context_compile import compile_source
from remove_success_push import encode

def at(t,path):
    for bit in path:
        t=t[int(bit)]
    return t

def replace(t,path,x):
    if not path:return x
    b=int(path[0])
    both=list(t)
    both[b]=replace(both[b],path[1:],x)
    return tuple(both)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--one',action='store_true')
    one=parser.parse_args().one
    stem='split-one-gate' if one else 'split-gate'
    old=e.tree
    pop=at(old,'01')
    assert e.sp.size(pop)==14 and pop[1]==(('CD',6),(('CI',5),('CC',2)))
    tail=(pop[0],(('CD',6),('CC',1)))
    assert e.sp.boundary(tail)==(0,0,False)
    # Zero takes the right arm. Nonzero decrements then restores T and exits.
    guard=((('CD',1),(('CI',1),('CB',1))),tail if one else (tail,tail))
    assert e.sp.boundary(guard)==(0,0,False)
    # Preserve the slot formerly used for the outgoing CB1. A trailing right
    # edge introduces no new enclosing left branch for that CB1 to target.
    jump_path=e.rows[3692][0]
    assert at(old,jump_path)==('CB',1)
    adding=replace(old,jump_path,(guard,('CB',1)))
    begin=3584 if one else 3557
    removed=3611-begin
    tree=e.sp.apply_closed_splices(adding,{(begin,3631):e.mac['F']})
    sites=e.s.sites(tree)
    raw=e.s.compact(sites)
    (HERE/(stem+'.sites.json')).write_bytes(raw)
    assert e.sp.cfg_intervals(sites)==e.sp.cfg_arithmetic(sites)
    cfg=e.s.graph_intervals(sites)
    # 54 deleted instructions before the guard; cleanup is inserted at 3692.
    start=3692-removed
    length=e.sp.size(guard)
    def shifted(i):
        if i<=begin:return i
        if i<3611:raise AssertionError(('entry to removed code',i))
        return i-removed+(length if i>3692 else 0)
    oldcfg=e.s.graph_intervals(e.rows)
    checked=0
    for i,(act,dests) in enumerate(oldcfg):
        if begin<=i<3611 or i==3692:continue
        j=shifted(i)
        assert cfg[j]==[act,[shifted(x) for x in dests]],(i,j,oldcfg[i],cfg[j])
        checked+=1
    assert cfg[start+length]==[oldcfg[3692][0],[shifted(x) for x in oldcfg[3692][1]]]
    # Test only the newly inserted code from exact post-guard register files.
    def pair(a,b):
        return (a+b)*(a+b+1)//2+b
    fixtures=0
    for u in range(4):
        for v in range(4):
            for saved in range(4):
                for top in (0,1,4,17):
                    regs=[2,top,pair(u,pair(v,saved)),0,0,0,0,0,11]
                    initial=regs[:]
                    pc=start
                    for _ in range(100000):
                        if pc==start+length:break
                        act,dests=cfg[pc]
                        if act[0]=='increment':
                            regs[act[1]]+=1
                            pc=dests[0]
                        elif act[0]=='decrement':
                            pos=regs[act[1]]>0
                            regs[act[1]]-=int(pos)
                            pc=dests[int(pos)]
                        else:pc=dests[0]
                    else:raise AssertionError('fixture fuel')
                    if top==0:initial[2]=pair(v,saved) if one else saved
                    assert regs==initial,(u,v,saved,top,regs,initial)
                    fixtures+=1
    rec=dict(metrics=e.s.metrics(tree),source_sha256=hashlib.sha256(raw).hexdigest(),
             old_sites_checked=checked,cleanup_sites=length,branch_fixtures=fixtures)
    try:
        t=compile_source(tree)
        raw=encode(t)
        name=f'{stem}-{len(t)//2}.native.tm'
        (HERE/name).write_bytes(raw)
        rec.update(candidate=name,literal_states=len(t)//2,literal_sha256=hashlib.sha256(raw).hexdigest())
        rec['primitive_verification']=verify(t,sites)
    except (ValueError,KeyError) as ex:
        rec['allocation_obstacle']=str(ex)
    (HERE/(stem+'.json')).write_text(json.dumps(rec,indent=2)+'\n')
    print(json.dumps(rec))

if __name__=='__main__':main()
