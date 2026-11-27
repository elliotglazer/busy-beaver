"""Bounded cost screen for N's seven algebraic rows plus real walker helpers.
The critical walker is not yet lowered. This output is not a full candidate,
not a state count and not a lower bound on any eventual implementation.
"""
from pathlib import Path
import sys,json,time,hashlib
HERE=Path(__file__).resolve().parent
LANES=HERE.parents[1]
sys.path[:0]=[str(LANES/'q-machine'),str(LANES/'emitter-sharing')]
import binary_formula_n as b
import binary_parser_core as core
import word_dp
q=b.q;s,sp=q.s,q.sp
I=lambda a,b:('I',a,b)
E=lambda a,b:('E',a,b)
B=lambda a,b:('B',a,b)
a,bb,c='a','b','c';f='1';l=E(B(B(a,bb),c),B(a,bb));aa=E(B(a,c),a)
rows=[('N2f',I(l,I(I(aa,f),E(c,bb)))),('N2l',I(aa,l)),
 ('D',E(B(B(a,bb),bb),B(a,bb))),('CO',I(E(c,a),I(E(c,bb),E(a,bb)))),
 ('BL',I(E(a,bb),E(B(a,c),B(bb,c)))),('BR',I(E(a,bb),E(B(c,a),B(c,bb)))),
 ('N1',I(E(B('0',a),'0'),f))]
mac=dict(b.mac);mac['B']=sp.serial([q.pair2,q.inc,q.inc])
def tokens(x):
    return [x]if isinstance(x,str)else tokens(x[1])+tokens(x[2])+[x[0]]
word=[t for _,f in rows for t in tokens(f)]
emitter=q.old.q.balance([mac[t]for t in word])
edits=dict(b.edits);edits[(503,3658)]=emitter
tree=sp.apply_closed_splices(q.pa.tree,edits)

def rename(tree,old,new):
    if s.leaf(tree):
        op,arg=tree;return(op,new if op in('CI','CD')and arg==old else arg)
    return tuple(rename(x,old,new)for x in tree)

# Real source building blocks expected in a lowering, with full register ABI.
unpair=rename(q.pa.N['node17'],2,1)
halve=core.pop_binary(1,6,7)
CI,CD=core.CI,core.CD
seq,branch=core.seq,core.if_dec
def tag(n):return seq(*[CI(3)for _ in range(n)])
# ABI input: current code r1, mode r3=0 formula/1 term, scratch r6=r7=0.
# Output: tag r3=0 leaf/1 I/2 E/3 B/4 EPS/5 Bound;
# r1 is right child/body/index, r6 left child iff binary. r7=0.
# All other registers are preserved. Literal leaves remain r1=0 or1.
formula_large=seq(CI(1),CI(1),halve,
    branch(7,seq(CD(1),unpair,tag(2)),seq(unpair,tag(1))))
formula_decode=branch(1,branch(1,formula_large,CI(1)),core.clear(7))
term_odd=seq(halve,branch(7,tag(5),tag(4)))
term_even=seq(CD(1),unpair,tag(3))
term_decode=branch(1,seq(CI(1),halve,branch(7,term_odd,term_even)),core.clear(7))
decoder=branch(3,term_decode,formula_decode)

def main():
    checks=0
    for x in range(17):
        for y in range(17):
            n=(x+y)*(x+y+1)//2+y
            out,_=core.execute(unpair,[11,n,13,17,19,23,0,0,29],100000)
            assert out==[11,y,13,17,19,23,x,0,29];checks+=1
    for n in range(129):
        out,_=core.execute(halve,[11,n,13,17,19,23,0,0,29],100000)
        assert out==[11,n//2,13,17,19,23,0,n%2,29];checks+=1
    decode_checks=0
    from epsilon_closed import decode
    for mode in(0,1):
        for n in range(513):
            ast=decode(n,'f'if mode==0 else't');kind=ast[0]
            if kind in('T','F','Z'):want=(n,0,0)
            elif kind=='BOUND':want=(ast[1],5,0)
            elif kind=='EPS':want=((n-1)//4,4,0)
            else:
                qn=n//2 if kind=='I'else(n-3)//2 if kind=='E'else(n-2)//2
                from epsilon_closed import unpair as inverse_pair
                x,y=inverse_pair(qn);want=(y,{'I':1,'E':2,'B':3}[kind],x)
            out,_=core.execute(decoder,[11,n,13,mode,19,23,0,0,29],200000)
            assert out==[11,want[0],13,want[1],19,23,want[2],0,29],(mode,n,out,want)
            decode_checks+=1
    initial=s.metrics(tree);word_dp.e.mac=mac
    offset=503+sum(sp.size(v)-(hi-lo)for(lo,hi),v in edits.items()if hi<=503)
    start=time.monotonic()
    opt=word_dp.optimize(tree,offset,offset+sp.size(emitter),word,width=1,zero_bound=6)
    assert s.graph_intervals(s.sites(tree))==s.graph_intervals(s.sites(opt))
    assert [r[1:]for r in s.sites(tree)]==[r[1:]for r in s.sites(opt)]
    report={'status':'N_SEVEN_ROW_SOURCE_SCREEN_NOT_EPSILON_MACHINE',
      'raw_metrics':initial,'optimized_metrics':s.metrics(opt),'algebraic_rows':rows,
      'critical_family_lowered':False,'scope_checks_lowered':False,
      'real_helper_checks':checks,'decoder_checks':decode_checks,
      'real_helper_metrics':{'unpair_top':s.metrics(unpair),'halve_top':s.metrics(halve),'exact_top_decoder':s.metrics(decoder)},
      'source_plus_decoder_structural_inventory':s.metrics((opt,decoder)),
      'macro_metrics':{k:s.metrics(v)for k,v in mac.items()if k in('I','E','B','a','b','c','0','1')},
      'optimization_seconds':time.monotonic()-start,
      'source_sha256':hashlib.sha256(s.compact(s.sites(opt))).hexdigest(),
      'scope':'Cost screen only. Full scoped critical opening and call/stack control not lowered; no state-count or lower-bound claim.'}
    (HERE/'epsilon-source-screen.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:report[k]for k in('status','raw_metrics','optimized_metrics','real_helper_checks','real_helper_metrics','decoder_checks','source_plus_decoder_structural_inventory','optimization_seconds')}))
if __name__=='__main__':main()
