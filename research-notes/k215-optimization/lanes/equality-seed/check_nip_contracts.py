"""Small symbolic replay of the adjusted no-G completeness compiler blocks.
This checks fixed finite command recipes over arbitrary AST parameters and an
opaque untouched stack tail. It is not an unbounded machine simulation proof.
"""
from pathlib import Path
import json
from dataclasses import dataclass, replace
from check_source_binding import I,Q,expected
HERE=Path(__file__).resolve().parent
TAIL=('opaque original stack',)
class OpaquePop(Exception):pass

def P(h,t):return ('P',h,t)
def push(xs,s):
    for x in reversed(xs):s=P(x,s)
    return s
def plus(a,b):
    if a==0:return b
    if b==0:return a
    return a+b if isinstance(a,int) and isinstance(b,int) else ('+',a,b)
def inst(f,env):
    if isinstance(f,str):return env.get(f,f)
    return (f[0],inst(f[1],env),inst(f[2],env))
def axlist(a,h,b,c,u):
    # Source checker proves this ordering. All outer tags are I or Q,
    # so every row differs from numeral 1 by its residue modulo 4.
    fs=expected(True)[:-1]
    return [inst(f,dict(a=a,b=b,c=c,u=u,F=1)) for f in reversed(fs)]+[Q(u,h)]
@dataclass(frozen=True)
class W:
    tw:object
    ws:object
    d:object=0
    h:object=0

def gate(a,b,c):return 0 if c==a or c==b else ('gate',a,b,c)
def ax(w,c,x,y,u):
    if w is None:return None
    aa=plus(plus(w.d,x),u);bb=plus(w.h,y);uu=plus(w.d,x)
    return W(gate(aa,bb,c),push(axlist(aa,w.h,bb,c,uu)+[w.tw],w.ws))
def nip(w):
    if w is None or w.h==1:return None
    if not (isinstance(w.ws,tuple) and len(w.ws)==3 and w.ws[0]=='P'):raise OpaquePop()
    return replace(w,ws=w.ws[2],h=w.ws[1])
def nips(w,n):
    for _ in range(n):w=nip(w)
    return w
def drop(w):return None if w is None else replace(w,tw=w.h,ws=P(w.tw,w.ws))
def mp_ok(w,b):
    if w is None:return None
    assert w.h==I(w.tw,plus(w.d,b))
    return W(plus(w.d,b),P(0,w.ws),plus(w.d,b),0)
def discard(w,count=9):
    # w.d=w.h=0. I(w.tw,1)>0 since P(w.tw,1)>=1, so MP 1 fails.
    assert w.d==0 and w.h==0
    w=W(0,w.ws,1,0)
    return nips(ax(w,1,0,0,0),count)
def gen(w,i,count=8):
    return nips(drop(nips(ax(nip(drop(w)),i,i,0,0),count)),2)
def mp_block(a,b,count=9):
    # The two input theorem blocks supply A and I(A,B), each preserving S.
    w=drop(W(a,TAIL))
    w=replace(w,tw=I(a,b))
    w=nip(drop(nip(w)))
    if w is None:return None
    w=mp_ok(w,b)
    return nips(drop(nips(ax(w,b,0,0,0),count)),2)

def main():
    initial=W('arbitrary previous tw',TAIL)
    assert discard(initial)==W(0,TAIL)
    rows=axlist('A',0,'B','C','U')
    assert len(rows)==8 and all(isinstance(f,tuple) and f[0] in ('I','Q') for f in rows)
    select=[]
    for j in range(1,8):
        # Start after discard and AX(C,U,B,A-U), with U<=A.
        w=W(gate('A','B','C'),push(rows+[0],TAIL))
        w=nips(drop(nips(w,j)),10-j)
        assert w==W(rows[j-1],TAIL),j
        select.append({'row':j,'formula_head':f'rho{j if j<7 else 8}','select_nips':j,'cleanup_nips':10-j})
    w=W(gate('A','B','C'),push(rows+[0],TAIL))
    assert nips(w,9)==W(gate('A','B','C'),TAIL)
    assert gen(W('H',TAIL),'i')==W(Q('i','H'),TAIL)
    assert gen(W(1,TAIL),'i')==W(Q('i',1),TAIL)
    assert mp_block('A','B')==W('B',TAIL)
    assert mp_block(1,'B') is None
    assert mp_block('A',1) is None
    # Discharge the important off-by-one risk. Each old count pops original S.
    negative={}
    for label,fn in [('old_discard_10',lambda:discard(initial,10)),
                     ('old_gen_selector_9',lambda:gen(W('H',TAIL),'i',9)),
                     ('old_mp_cleanup_10',lambda:mp_block('A','B',10))]:
        try:fn()
        except OpaquePop:negative[label]='rejected: attempted to pop opaque original stack'
        else:raise AssertionError(('old compiler constant unexpectedly accepted',label))
    report={'status':'pass','ax_list_length':8,'pushed_including_old_tw':9,'leaf_contracts':select,
            'discard_nips':9,'bundle_nips':9,'gen_selector_nips':8,'mp_cleanup_nips':9,
            'generalization_of_falsity':'passes; AX resets cache before next NIP',
            'mp_falsity_branches':'A=1 or B=1 both halt as allowed by Contract',
            'negative_controls':negative,
            'required_generic_arithmetic':['I(x,y) is divisible by 4; Q(x,y) is 2 modulo 4. Hence all eight AX rows and both gate branches differ from 1.','I(T,1)>0 from P(T,1)>=1, so discard first MP always fails.','U+(A-U)=A for U<=A.'],
            'scope':'Fixed command recipes replayed symbolically with arbitrary term parameters and an opaque untouched stack tail. This is an independent finite compiler-block check, not a formal Lean theorem.'}
    (HERE/'nip-contract-result.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))
if __name__=='__main__':main()
