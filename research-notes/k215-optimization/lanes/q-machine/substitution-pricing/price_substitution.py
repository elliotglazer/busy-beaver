"""One competitiveness screen for the complete substitution-only calculus.

This is NOT a sound candidate: five row guards are deliberately omitted.
It prices real numeric constructors and fixed-depth projection macros.
No physical table is emitted and no DAG/state lower bound is claimed.
"""
from pathlib import Path
from collections import Counter
import hashlib
import json
import sys
import time

HERE=Path(__file__).resolve().parent
QDIR=HERE.parent
LANES=QDIR.parent
sys.path[:0]=[str(LANES/'formula-encoding/pa196-backend'),str(LANES/'formula-encoding'),str(QDIR),str(LANES/'emitter-sharing')]
import baseline as pa
import binary_parser_core as core
import word_dp
s,sp=pa.s,pa.sp

def B(op,a,b):return op,a,b
I=lambda a,b:B('I',a,b)
R=lambda a,b:B('R',a,b)
Q=lambda a,b:B('Q',a,b)
P=lambda a,b:B('P',a,b)
S=lambda a,b:B('S',a,b)
L=lambda a:('L',a)
V=lambda a:('V',a)
F='F'

# The three native arbitrary inputs are p=a, r=b, s=c. p packs x,y.
p,r,t='a','b','c'
x,y=L(p),V(p)
rows=[
 ('SF',S(p,P(F,F)),[]),
 ('SR0',S(p,P(R(r,t),R(r,t))),[['ne',x,r],['ne',x,t]]),
 ('SR2',S(p,P(R(x,x),R(y,y))),[]),
 ('SRL',S(p,P(R(x,r),R(y,r))),[['ne',x,r]]),
 ('SRR',S(p,P(R(r,x),R(r,y))),[['ne',x,r]]),
 ('SI',I(S(p,r),I(S(p,t),S(p,P(I(L(r),L(t)),I(V(r),V(t)))))),[]),
 ('SQ',I(S(p,r),S(p,P(Q(t,L(r)),Q(t,V(r))))),[['ne',t,x],['ne',t,y]]),
 ('SB',I(S(P(x,r),P(t,t)),S(p,P(Q(r,t),Q(r,t)))),[]),
 ('US',I(S(p,r),I(Q(x,L(r)),V(r))),[]),
 ('UB',I(S(p,P(r,r)),I(Q(x,I(r,t)),I(r,Q(x,t)))),[['ne',x,y]]),
 ('EFQ',I(F,p),[]),
]

def immutable(v):
    if isinstance(v,list):
        if v==['F']:return F
        return tuple(immutable(x)for x in v)
    return str(v)if isinstance(v,int)else v

formula_path=LANES/'k-schema/full-q/as-formulas.json'
reset=immutable(json.loads(formula_path.read_text())['coextensional_equality_reset'])
rows.append(('RESETc',reset,[]))

inc=('CI',1)
four=((inc,inc),(inc,inc))
replacements=0
def pair_one(tree):
    global replacements
    if tree==four:
        replacements+=1
        return inc
    return tree if s.leaf(tree)else tuple(pair_one(z)for z in tree)

def rename(tree):
    if s.leaf(tree):
        op,arg=tree
        return op,1 if op in ('CI','CD')and arg==2 else arg
    return tuple(rename(z)for z in tree)

pair_macro=pair_one(pa.mac['I'])
assert replacements==1
unpair=rename(pa.N['node17'])
left=sp.serial([unpair,core.clear(1),core.loop_dec(6,('CI',1))])
right=sp.serial([unpair,core.clear(6)])
mac={k:pa.mac[k]for k in ('a','b','c','I','Q','F')}
mac.update(P=pair_macro,S=pa.mac['E'],L=left,V=right,
           R=sp.serial([pa.mac['I']]+[inc]*5))
for n in range(4):mac[str(n)]=sp.serial([pa.mac['Z']]+[inc]*n)

def tokens(f):
    if isinstance(f,str):return [f]
    if len(f)==2:return tokens(f[1])+[f[0]]
    op,a,b=f
    if op=='Q':a,b=b,a
    return tokens(a)+tokens(b)+[op]

def balanced(items):
    if len(items)==1:return items[0]
    n=len(items)//2
    return balanced(items[:n]),balanced(items[n:])

def test_macros():
    cases=0
    for a in range(17):
        for b in range(17):
            n=(a+b)*(a+b+1)//2+b
            initial=[13,n,19,23,29,31,0,0,37]
            for macro,want in ((left,a),(right,b)):
                final,steps=core.execute(macro,initial,100000)
                assert final==[13,want,19,23,29,31,0,0,37]
                cases+=1
    def pair(a,b):return (a+b)*(a+b+1)//2+b
    for a in range(5):
        for b in range(5):
            initial=[13,b,pair(a,9),23,29,31,0,0,37]
            for name,k,off in [('P',1,0),('I',4,0),('R',4,5),('Q',4,2),('S',4,3)]:
                final,steps=core.execute(mac[name],initial,100000)
                assert final==[13,k*pair(a,b)+off,9,23,29,31,0,0,37],(name,a,b,final)
                cases+=1
    return cases

def main():
    cases=test_macros()
    word=[t for _,f,_ in rows for t in tokens(f)]
    emitter=balanced([mac[t]for t in word])
    tree=sp.apply_closed_splices(pa.tree,{(503,3658):emitter})
    initial=s.metrics(tree)
    word_dp.e.mac=mac
    started=time.monotonic()
    # One whole-word attempt reached the existing35,000-node cap. Do not
    # enlarge it. A bounded per-row pass provides a reproducible fallback.
    opt=tree
    layout_note='Whole-word attempt reached the35,000-node cap; one per-row fallback,20seconds maximum.'
    offset=503
    completed_rows=[]
    for name,f,_ in rows:
        row_tokens=tokens(f)
        length=sum(sp.size(mac[t])for t in row_tokens)
        if time.monotonic()-started>20:break
        try:
            opt=word_dp.optimize(opt,offset,offset+length,row_tokens,width=1,zero_bound=6)
            completed_rows.append(name)
        except (RuntimeError,ValueError):
            pass
        offset+=length
    before=s.sites(tree);after=s.sites(opt)
    assert [r[1:]for r in before]==[r[1:]for r in after]
    assert s.graph_intervals(before)==s.graph_intervals(after)==s.graph_arithmetic(after)[0]
    raw=s.compact(after)
    path=HERE/'constructor-skeleton.sites.json';path.write_bytes(raw)
    report={'status':'CONSTRUCTOR_SKELETON_ONLY_NOT_A_VALID_MACHINE',
      'source':str(path),'source_sha256':hashlib.sha256(raw).hexdigest(),
      'formula_source_sha256':hashlib.sha256(formula_path.read_bytes()).hexdigest(),
      'raw_metrics':initial,'optimized_metrics':s.metrics(opt),
      'row_asts':[{'name':n,'formula':f,'OMITTED_guards':g,'macro_counts':dict(Counter(tokens(f)))}for n,f,g in rows],
      'total_macro_counts':dict(Counter(word)),'primitive_macro_checks':cases,
      'macro_metrics':{k:s.metrics(v)for k,v in mac.items()},
      'optimization_seconds':time.monotonic()-started,
      'layout_note':layout_note,'rows_with_completed_layout':completed_rows,
      'omitted_guard_rows':[n for n,_,g in rows if g],
      'source_replacement_interval':[503,3658],
      'scope':'Real constructor/projection macros, but five guards omitted and old final gate retained. Competitiveness screen only, not a sound candidate or a DAG/state lower bound.'}
    (HERE/'price-report.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:report[k]for k in ('status','source_sha256','raw_metrics','optimized_metrics','primitive_macro_checks','optimization_seconds','omitted_guard_rows','total_macro_counts')}))

if __name__=='__main__':main()
