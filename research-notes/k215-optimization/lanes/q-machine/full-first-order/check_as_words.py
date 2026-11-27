"""Exact generic command identities for the nine-head full-FOL AS stack."""
from pathlib import Path
import json
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import check_q_pa_words as w

def main():
    w.M=9
    w.heads=lambda D,H,c,d,h: [w.Code('head',(j,D,H,c)) for j in range(7,0,-1)]+[w.Code('rho',(D,c,H,d)),w.Code('U',(d,h))]
    w.gate=lambda c,D,H: 0 if c==D or c==H else w.Code('gate',(c,D,H))
    w.POP=[w.AX(0,0,0)]+[w.SHIFT]*11
    w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*9+[w.MP(0)]
    w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*10+[w.MP(0)]
    t,stack,d,h,a,D,H,c,b=[w.var(n) for n in ('t','stack','d','h','a','D','H','c','b')]
    assert w.run(w.POP,(t,w.cons(a,stack),d,h))==(t,stack,0,a)
    assert w.run(w.PUSH,(t,stack,d,h))==(0,w.cons(t,stack),0,0)
    assert w.run(w.DISCARD,(t,stack,0,0))==(0,stack,0,0)
    checks=3
    for j in range(1,8):
        word=w.DISCARD+[w.AX(c,D,H)]+[w.SHIFT]*(j+1)+w.pops(9-j)
        assert w.run(word,(t,stack,0,0))==(w.heads(D,H,c,0,0)[j-1],stack,0,0)
        checks+=1
    assert w.run(w.DISCARD+[w.AX(1,0,0)]+w.pops(10),(t,stack,0,0))==(w.Code('gate',(1,0,0)),stack,0,0)
    checks+=1
    for u in (0,1,w.var('u',positive=True)):
        x=w.var('offset')
        word=w.DISCARD+([] if u==0 else [w.MP(u)])+[w.AX(b,x,c)]+[w.SHIFT]*9+w.POP
        assert w.run(word,(t,stack,0,0))==(w.Code('rho',(w.add(u,x),b,c,u)),stack,0,0)
        checks+=1
    for ant in (0,1,w.var('positive_antecedent',positive=True)):
        word=[w.SHIFT,w.SHIFT,w.MP(b),w.AX(b,0,0)]+[w.SHIFT]*11
        assert w.run(word,(0,w.cons(ant,w.cons(w.I(ant,b),stack)),0,0))==(None if ant==1 else (b,stack,0,0))
        checks+=1
    assert w.run([w.AX(c,D,H)]+[w.SHIFT]*10,(t,stack,d,h))==(w.Code('U',(d,h)),stack,0,t)
    checks+=1
    result={'status':'PASS','identities':checks,'heads_above_saved_top':9,
      'pushed_items_including_saved_top':10,'pop_shifts':11,'push_shifts':9,'discard_shifts':10,
      'GEN_extraction':'AX(c,x,y); Shift^10 gives (U(d,h),old_stack,0,old_top)',
      'scope':'Exact symbolic PA command algebra; literal source AX formula binding is separate.'}
    (HERE/'as-command-words.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))

if __name__=='__main__':main()
