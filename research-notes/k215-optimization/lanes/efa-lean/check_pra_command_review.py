"""Bounded independent source binding and literal regressions for PRA243."""
from pathlib import Path
import json,hashlib,time,itertools
from math import isqrt
from check_pra_ax_producer_review import graph
ROOT=Path(__file__).resolve().parents[2];OWN=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
pair=lambda a,b:(a+b)*(a+b+1)//2+b
imp=lambda a,b:4*pair(a,b)
def decode(n):
    s=(isqrt(8*n+1)-1)//2;b=n-s*(s+1)//2
    return s-b,b

def main():
    started=time.monotonic()
    ps=[('lanes/pra-lean/pra243-command-refinement-source.txt','3cebb8b4bea6aac9aa37bd8b954f6719941e5506f602ac8b0bcf3fb66d3d1064'),('lanes/pra-lean/check-pra243-command-bindings.py','3b4738d3eaf7b00cda6ba28f82c3b2b0acb3410ff52fdb6880a9fc5749eb3bf3'),('lanes/pra-lean/pra243-command-bindings-check.json','c777e761f912d4fb7a3db537f3c85a0f677b044eb22d28894d208897350ea55d')]
    for path,h in ps:assert sha(ROOT/path)==h
    ev=json.loads((ROOT/ps[2][0]).read_text())
    for pin in ev['pins']:assert sha(ROOT/pin['path'])==pin['sha256'],pin
    cr=json.loads((ROOT/'lanes/emitter-sharing/pra-next/pra243-S-L/source.sites.json').read_text())
    br=json.loads((ROOT/'lanes/formula-encoding/pa196-backend/sites196.json').read_text())
    cg,bg=graph(cr),graph(br)
    def pc(i):
        if i<=50:return i
        assert i>=3693
        return i+142
    ids=list(range(50))+list(range(3693,3812));assert len(ids)==169
    for i in ids:
        j=pc(i)
        assert cr[j][1:]==br[i][1:] and cg[j]==[pc(k) for k in bg[i]]
    assert cg[48]==[3942,49] and cg[49]==[3835,50]
    assert cg[3941]==[25] and cg[3953]==[0] and cr[10][1:]==['CH',None]
    ticks=0
    def run(start,registers,stops):
        nonlocal ticks
        pc=start;r=list(registers);n=0
        while pc not in stops:
            _,op,arg=cr[pc];ds=cg[pc]
            if op=='CI':r[arg]+=1;pc=ds[0]
            elif op=='CD':
                if r[arg]==0:pc=ds[0]
                else:r[arg]-=1;pc=ds[1]
            elif op in ('CB','CC'):pc=ds[0]
            elif op=='CH':pc='halted'
            else:raise AssertionError(op)
            n+=1;ticks+=1
            assert n<1000000
            if ticks%10000==0:assert time.monotonic()-started<24
        return pc,r,n
    fetch=0
    for n,l in itertools.product(range(12),range(7)):
        _,r,duration=run(25,[n,7,3,0,2,5,0,0,l],{34})
        seed=n if l==0 else l-1;newn=n+1 if l==0 else n
        assert r==[newn,7,3,0,2,5,0,0,seed]
        assert duration==(7*n+4 if l==0 else 2)
        selector,tail=decode(seed)
        exit,r,_=run(34,r,{50,3835,3942})
        assert exit==(3942 if selector==0 else 3835 if selector==1 else 50)
        assert r==[newn,7,3,max(selector-2,0),2,5,0,0,tail]
        fetch+=1
    mpcases=0;zero_alias=False
    for t,d,x,w,tail in itertools.product(range(3),range(3),range(3),(0,3),(0,2)):
        v=d+x
        for h in sorted(set((0,1,imp(t,v),imp(t,v)+1))):
            exit,r,_=run(3835,[7,t,w,0,d,h,0,0,pair(x,tail)],{25,'halted'})
            eq=imp(t,v)==h
            assert exit==25 and r==[7,v if eq else 0,pair(0,w) if eq else w,0,v,0,0,0,tail]
            mpcases+=1
            if t==v==h==0:zero_alias=True
    assert zero_alias
    shiftcases=0;haltcases=0
    for t,h,w in itertools.product(range(5),range(5),range(9)):
        exit,r,n=run(3942,[7,t,w,0,3,h,0,0,19],{25,'halted'})
        if t+h==1:
            assert exit=='halted' and r==[7,h,w,0,3,0,0,0,19]
            assert n==6*t+7*h+11
            haltcases+=1
        else:
            hd,tl=decode(w)
            assert exit==25 and r==[7,h,tl,0,3,hd,0,0,19]
        shiftcases+=1
    enum=(ROOT/'lanes/bb196-lean-build/pa196/M6/Source/Enumeration.lean').read_text(encoding='utf-8')
    assert '| c+2 => let q := decode p.2; let r := decode q.2; ⟨.ax c r.1 q.1,r.2⟩' in enum
    assert '| .ax c x y,t => pair (c+2) (pair y (pair x t))' in enum
    for c,x,y,tail in itertools.product(range(3),range(3),range(3),range(3)):
        outer=decode(pair(c+2,pair(y,pair(x,tail))));q=decode(outer[1]);r=decode(q[1])
        assert (outer[0]-2,r[0],q[0],r[1])==(c,x,y,tail)
    # The lag is structural, independent of arithmetic values or formula lengths.
    heads=[f'f{j}' for j in range(11,0,-1)]+[2]
    t,h,stack='G',0,heads+['T','z','tail']
    lag=[]
    for j in range(1,15):
        t,h,stack=h,stack[0],stack[1:]
        lag.append([j,t,h,list(stack)])
    assert lag[11]==[12,'f1',2,['T','z','tail']]
    assert lag[12]==[13,2,'T',['z','tail']]
    assert lag[13]==[14,'T','z',['tail']]
    assert lag[12][1:]!=lag[13][1:]
    negative=[]
    for row,bad in [(48,[49,3942]),(49,[50,3835]),(3941,[0]),(3953,[25])]:
        assert cg[row]!=bad;negative.append(f'wrong targets at{row}')
    assert pair(2,pair(1,pair(0,0)))!=pair(2,pair(0,pair(1,0)))
    negative.append('swapped AX x/y fields')
    elapsed=time.monotonic()-started;assert elapsed<25
    result={'status':'PASS_INDEPENDENT_SOURCE_COMMAND_REVIEW_NOT_LEAN','source_pins':[{'path':p,'sha256':h} for p,h in ps],'dependency_pins_checked':len(ev['pins']),'non_AX_rows':169,'relocation':142,'literal_regressions_not_unbounded_proof':{'fetch':fetch,'MP':mpcases,'MP_zero_alias':zero_alias,'Shift':shiftcases,'Shift_halted':haltcases,'primitive_steps_total':ticks},'symbolic_stack_lag':lag,'negative_controls':negative,'seconds':elapsed,'required_corrections':[]}
    out=OWN/'pra-command-independent-check.json';s=json.dumps(result,indent=2)+'\n';assert len(s.encode())<3*1024**2;out.write_text(s,encoding='utf-8')
    print(json.dumps({k:result[k] for k in ['status','non_AX_rows','literal_regressions_not_unbounded_proof','seconds']}))
    print(sha(out),len(s.encode()))
if __name__=='__main__':main()
