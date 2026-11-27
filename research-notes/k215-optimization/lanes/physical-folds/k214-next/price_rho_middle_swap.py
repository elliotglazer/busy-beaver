"""Only swap the middle two dominated-rho8 parameters in accepted K214."""
from pathlib import Path
import hashlib
import json
import sys

HERE=Path(__file__).resolve().parent
L=HERE.parents[1]
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'))
import baseline as e
ACCEPTED=L/'formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json'
assert hashlib.sha256(ACCEPTED.read_bytes()).hexdigest()=='cb95a219e1f4fd9fbd620fd1667312ef31975c24457adf23a01c45fa86aee8bb'
base=e.s.tree(json.loads(ACCEPTED.read_text()))
assert e.flat(base)[:503]==e.flat(e.tree)[:503]

spans=[(145,171),(317,343),(370,396),(396,422)]
def modify(t,start=0):
    if e.s.leaf(t):
        op,arg=t
        if any(lo<=start<hi for lo,hi in spans)and op in ('CI','CD')and arg in (3,5):
            return op,8-arg
        return t
    return modify(t[0],start),modify(t[1],start+e.sp.size(t[0]))

def main():
    tree=modify(base)
    original=e.s.sites(base);rows=e.s.sites(tree)
    oldcfg=e.s.graph_intervals(original);cfg=e.s.graph_intervals(rows)
    assert cfg==e.s.graph_arithmetic(rows)[0]
    changed=[]
    for i,(old,new)in enumerate(zip(original,rows)):
        assert old[0]==new[0]
        assert oldcfg[i][1]==cfg[i][1]
        inside=any(a<=i<b for a,b in spans)
        if not inside:assert old==new and oldcfg[i]==cfg[i]
        elif old!=new:
            assert old[1]==new[1]and old[1]in('CI','CD')and old[2]+new[2]==8
            changed.append(i)
    # Each modified copy macro has precisely the other parameter's effect;
    # branch depths and every other register operation are unchanged.
    for a,b in spans:
        old=original[a:b];new=rows[a:b]
        assert any(x[1]in('CI','CD')and x[2]in(3,5)for x in old)
        for x,y in zip(old,new):
            want=8-x[2]if x[1]in('CI','CD')and x[2]in(3,5)else x[2]
            assert y[1:]==[x[1],want]
    # Symbolic execution of the exact published prefix's primitive macros.
    ops=['push','copyH','push','copyD','cons','incT','incT',
         'readH','push','copyA','push','copyD','cons','readD',
         'push','copyD','cons','push','copyD','push','copyA',
         'cons','push','copyH','push','copyA','cons','cons','cons']
    def add(a,b):
        if a==0:return b
        if b==0:return a
        if isinstance(b,int)and isinstance(a,tuple)and a[0]=='C':return ('C',a[1],a[2]+b,a[3],a[4])
        return ('add',a,b)
    C=lambda a,b:('C',4,0,a,b)
    top='old_top';stack=[];reg={'A':'A','D':'d','H':'h'}
    for op in ops:
        if op=='push':stack.append(top);top=0
        elif op.startswith('copy'):top=add(top,reg[op[-1]])
        elif op=='readH':reg['H']=add(reg['H'],'y')
        elif op=='readD':reg['D']=add(reg['D'],'x')
        elif op=='cons':top=C(stack.pop(),top)
        elif op=='incT':top=add(top,1)
        else:raise AssertionError(op)
    A,D,H=reg['A'],reg['D'],reg['H']
    want=C(C(C(A,'d'),D),C(C(D,A),C(H,A)))
    assert top==want
    assert stack==['old_top',('C',4,2,'h','d')]
    raw=e.s.compact(rows)
    path=HERE/'rho-middle-swap.sites.json';path.write_bytes(raw)
    result={'status':'EXACT_RHO_MIDDLE_SWAP_SOURCE_PASS','source':str(path),
      'source_sha256':hashlib.sha256(raw).hexdigest(),'metrics':e.s.metrics(tree),
      'changed_register_operation_indices':changed,'copy_spans':spans,
      'all_source_paths_preserved':True,'all_control_destinations_preserved':True,
      'new_rho':'rho8(D,H,A,d)','bound_unchanged':'d<=D=d+x',
      'new_selector':'offset(u); AX(c,a-u,b) selects rho8(a,b,c,u)',
      'old_selector':'offset(u); AX(b,a-u,c)',
      'prefix_stack':['old_top','Q_d(h)'],'prefix_symbolic_operations':len(ops),
      'bad_CI1_sites':[i for i,(p,o,a)in enumerate(rows)if o=='CI'and a==1 and p.endswith('000000')],
      'scope':'Exact same dominated axiom schema set. One K214-source role swap, no allocation.'}
    (HERE/'rho-middle-swap-result.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))

if __name__=='__main__':main()
