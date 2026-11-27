"""Second bounded epsilon screen: E and B share the same numeric constructor.
Term grammar: 0 and 1 constants; B=2P+3; EPS=4A+2; Bound=4k+4.
Formula grammar unchanged. This is still not a complete epsilon machine.
"""
from pathlib import Path
import json,time
import epsilon_source_screen as e
s,sp,core=e.s,e.sp,e.core
CI,CD,seq,branch=e.CI,e.CD,e.seq,e.branch
from epsilon_closed import unpair
mac=dict(e.mac);mac['B']=mac['E']
word=[t for _,f in e.rows for t in e.tokens(f)]
emitter=e.q.old.q.balance([mac[t]for t in word])
edits=dict(e.b.edits);edits[(503,3658)]=emitter
tree=sp.apply_closed_splices(e.q.pa.tree,edits)
# Tags:0leaf,1I,2E/B,3EPS,4Bound. Output child/index ABI as before.
even_term=seq(e.halve,branch(7,e.tag(3),seq(CD(1),e.tag(4))))
even_formula=seq(e.unpair,e.tag(1))
odd_both=seq(CD(1),e.unpair,core.clear(3),e.tag(2))
large=seq(CI(1),CI(1),e.halve,branch(7,odd_both,branch(3,even_term,even_formula)))
decoder=branch(1,branch(1,large,seq(CI(1),core.clear(3))),core.clear(3))

def main():
    count=0
    for mode in(0,1):
        for n in range(513):
            if n in(0,1):want=(n,0,0)
            elif n%2:
                x,y=unpair((n-3)//2);want=(y,2,x)
            elif mode==0:
                x,y=unpair(n//2);want=(y,1,x)
            elif n%4==2:want=((n-2)//4,3,0)
            else:want=((n-4)//4,4,0)
            out,_=core.execute(decoder,[11,n,13,mode,19,23,0,0,29],200000)
            assert out==[11,want[0],13,want[1],19,23,want[2],0,29],(mode,n,out,want)
            count+=1
    e.word_dp.e.mac=mac
    offset=503+sum(sp.size(v)-(hi-lo)for(lo,hi),v in edits.items()if hi<=503)
    start=time.monotonic()
    opt=e.word_dp.optimize(tree,offset,offset+sp.size(emitter),word,width=1,zero_bound=6)
    assert s.graph_intervals(s.sites(tree))==s.graph_intervals(s.sites(opt))
    report={'status':'SHARED_E_B_SOURCE_SCREEN_NOT_EPSILON_MACHINE',
      'term_grammar':{'zero':0,'auxiliary_constant':1,'B':'2*P+3','EPS':'4*A+2','Bound':'4*k+4'},
      'source_metrics':s.metrics(opt),'decoder_metrics':s.metrics(decoder),
      'source_plus_decoder_structural_inventory':s.metrics((opt,decoder)),
      'decoder_checks':count,'optimization_seconds':time.monotonic()-start,
      'still_missing':['continuation stack and returns','scope comparisons','reconstruction','critical wrapper and calls'],
      'scope':'Exact numeric decoder and N seven-row source only. No complete epsilon source, literal states, or lower-bound claim.'}
    Path(__file__).with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report))
if __name__=='__main__':main()
