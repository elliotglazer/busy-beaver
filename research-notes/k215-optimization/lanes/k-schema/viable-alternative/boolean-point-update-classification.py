"""Exhaustive 3-variable implication-tree cost certificate, no machine claims."""
import json
from pathlib import Path

def solve():
    d={0:(0,'F'),170:(0,'X'),204:(0,'Y'),240:(0,'Z')}
    changed=True
    while changed:
        changed=False
        for u,(cu,fu) in list(d.items()):
            for v,(cv,fv) in list(d.items()):
                w=(~u|v)&255;c=cu+cv+1
                if w not in d or c<d[w][0]:
                    d[w]=(c,('I',fu,fv));changed=True
    assert len(d)==256
    # This inequality gives a lower-bound induction for every formula tree.
    assert all(d[(~u|v)&255][0] <= d[u][0]+d[v][0]+1 for u in d for v in d)
    def eval_cost(f):
        if isinstance(f,str):return {'F':0,'X':170,'Y':204,'Z':240}[f],0
        u,cu=eval_cost(f[1]);v,cv=eval_cost(f[2])
        return (~u|v)&255,cu+cv+1
    assert all(eval_cost(f)==(u,c) for u,(c,f) in d.items())
    names={(0,0):'false',(0,1):'Y',(1,0):'notY',(1,1):'true'}
    rows=[]
    for f in range(16):
        rhs=sum(((f>>(int(bool(k&2))+2*int(bool(k&4))))&1)<<k for k in range(8))
        target=(~(170^rhs))&255
        rows.append({'function':f,'off_point':names[(f&1,(f>>1)&1)],
          'at_point':names[((f>>2)&1,(f>>3)&1)],'iff_mask':target,
          'minimal_implications':d[target][0],'witness':d[target][1]})
    return {'rows':rows,'costs':{str(u):c for u,(c,f) in sorted(d.items())},
      'certificate':'All 65536 implication inequalities checked; witnesses attain all 256 costs.',
      'scope':'Formula-tree I counts only, with F,X,Y,Z as leaves. Not source DAG or physical state counts.'}

if __name__=='__main__':
    print(json.dumps(solve(),indent=2))
