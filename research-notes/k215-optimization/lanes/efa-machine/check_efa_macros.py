"""Bounded source-macro and exact emitter/checker agreement tests."""
from pathlib import Path
import json,sys
import price_efa_horn as p
import efa_horn as h
import efa_algebra as a


def run(tokens,params):
    tree=(p.balance([p.mac[t] for t in tokens]),('CH',None))
    rows=p.s.sites(tree);graph,_=p.s.graph_arithmetic(rows)
    assert graph==p.s.graph_intervals(rows)
    regs=[0]*9
    for key,val in params.items():regs[{'a':4,'b':5,'c':3}[key]]=val
    before=list(regs);at=0
    for step in range(100000):
        op,targets=graph[at]
        if op[0]=='halt':
            assert all(regs[i]==before[i] for i in (0,3,4,5,8))
            assert regs[2]==regs[6]==regs[7]==0
            return regs[1],step
        if op[0]=='increment':regs[op[1]]+=1;at=targets[0]
        elif op[0]=='decrement':
            r=op[1]
            if regs[r]:regs[r]-=1;at=targets[1]
            else:at=targets[0]
        else:at=targets[0]
    raise AssertionError(('bounded macro step limit',tokens,params,regs,at))


def numeric(t,env):
    if isinstance(t,str):return int(t) if t.isdigit() else env[t]
    op,x,y=t;x=numeric(x,env);y=numeric(y,env)
    return {'C':a.C,'P':a.P,'BR':a.BR,'E':h.E,'I':h.Imp}[op](x,y)


if __name__=='__main__':
    machine='--machine' in sys.argv
    if machine:
        import efa_machine
        p.mac=efa_machine.mac
    cases=0;maximum=0
    for x in range(6):
        for y in range(6):
            for tag,m,o in [('C',4,0),('P',4,3),('BR',4,2),('I',2,0),('E',2,1)]:
                got,steps=run(['a','b',tag],{'a':x,'b':y})
                assert got==m*a.pair(x,y)+o
                cases+=1;maximum=max(maximum,steps)
    for n in (0,1,5,9,13,17,21,25):
        got,steps=run([str(n)],{});assert got==n;cases+=1
    agree=0
    for x in range(3):
        for y in range(3):
            for z in range(3):
                for i,t in enumerate(p.axes):
                    assert numeric(t,{'a':x,'b':y,'c':z})==h.axiom(i,x,y,z)
                    agree+=1
    out={'status':'PASS_BOUNDED_MACRO_CHECKS','macro_cases':cases,
         'maximum_macro_steps':maximum,'exact_emitter_checker_agreement':agree,
         'scope':'constructor/source checks only; no full binary TM yet'}
    Path(__file__).with_suffix('.machine.test.json' if machine else '.test.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out))


