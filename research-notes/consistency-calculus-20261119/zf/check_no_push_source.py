"""Source graph audit and bounded MP-success suffix calibration.

The finite calibration supports the accompanying arbitrary-register loop proof.
It is not itself a proof over all natural register values.
"""
from pathlib import Path
import json, sys
R=Path(__file__).resolve().parent
sys.path.insert(0,r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/emitter-sharing')
import source_language as s
old=json.loads((R/'zf-source-sites.json').read_text())
new=json.loads((R/'mp-no-zero-push207.sites.json').read_text())
assert len(old)==4341 and len(new)==4322
og=s.graph_intervals(old);ng=s.graph_intervals(new)
assert og==s.graph_arithmetic(old)[0] and ng==s.graph_arithmetic(new)[0]
removed=set(range(4302,4321))
def ordinal(i):
    if i==4302:i=4321
    assert i not in removed
    return i if i<4302 else i-19
incoming=[]
for i,(op,targets) in enumerate(og):
    if i in removed:continue
    j=ordinal(i)
    assert old[i][1:]==new[j][1:]
    for t in targets:
        if t in removed:incoming.append([i,t]);assert t==4302
    assert ng[j]==[op,[ordinal(t)for t in targets]],(i,j,og[i],ng[j])
assert incoming==[[4296,4302]]
def run(e,h,d,w):
    regs=[0,e,w,0,d,h,0,0,0];pc=4289
    for tick in range(50000):
        if pc==ordinal(4328):return regs,tick
        _,op,arg=new[pc];targets=ng[pc][1]
        if op=='CI':regs[arg]+=1;pc=targets[0]
        elif op=='CD':
            zero=regs[arg]==0
            if not zero:regs[arg]-=1
            pc=targets[0 if zero else 1]
        else:assert op in ('CC','CB');pc=targets[0]
    raise RuntimeError('fuel')
checked=0;maxsteps=0
for e in range(13):
    for h in range(13):
        for d in range(8):
            for w in range(8):
                out,ticks=run(e,h,d,w)
                assert out==[0,d if e==h else 0,w,0,d,0,0,0,0],(e,h,d,w,out)
                checked+=1;maxsteps=max(maxsteps,ticks)
report={'status':'PASS','scope':'Exact source CFG deletion audit plus finite suffix calibration','deleted_interval':[4302,4321],'incoming_to_deleted_interval':incoming,'all_retained_source_edges_preserved_except_skip':True,'removed_subtree_closed':s.boundary(s.subtree(s.tree(old),'1010101110'))==(0,0,False),'finite_cases':checked,'maximum_register_steps':maxsteps,'suffix_contract':'At old pc4289 with T=e,W=w,D=d,H=h,scratch6=scratch7=0, reach old pc4328 with T=(d if e=h else 0),W=w,D=d,H=0,scratch6=scratch7=0.'}
(R/'mp-no-zero-push207-source-check.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
