"""Full guarded native gate, keeping both vacuity conjuncts and symmetry."""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
D=Path(__file__).resolve().parent
import os
notes=Path(os.environ.get('Z2_NATIVE_NOTES_ROOT',D.parent))
sys.path.insert(0,str(notes/'z-native-k-20261128'))
from context import *
from zschema import simplify,parts
from replay_winner import squares,startup,read_table

def term():
    # Six physical names for separate named subterms; neither fixed sentence
    # ever binds a free variable of the opaque Separation matrix.
    c,x,y,u,t,k=1,2,3,4,5,6
    def same(i,j):
        lhs=Q(k,eqv(M(k,i),M(k,j)))
        rhs=Q(k,eqv(M(i,k),M(j,k)))
        return Q(k,I(M(i,k),M(j,k)))
    def in_(i,c,b): return Q(i,I(M(i,c),b))
    seed=ex(x,W(M(x,c),N(ex(t,W(same(t,x),M(t,x))))))
    pair=Q(t,eqv(M(t,u),O(same(x,t),same(y,t))))
    closure=in_(x,c,in_(y,c,ex(u,W(M(u,c),pair))))
    bound=ex(c,W(seed,closure))
    out=('+','A',3)
    sep=ex(out,Q(1,eqv(M(1,out),W(M(1,2),'A'))))
    v1,v2,sym,_=parts('plain')
    return simplify(N(I(v1,I(v2,N(W(sym,W(bound,sep)))))))

if __name__=='__main__':
    import json,time
    ast=term(); word=assemble(ast);symbolic(word,ast)
    print('operations',len(word),flush=True)
    accepted=False
    for lay in [0,1,2,3,4,5,6,7,8,'balanced']:
        try:
            raw,events=build(word,lay)
            windows,arms=replay(raw,events);boot=blank(raw)
            mask=live_arms(raw,arms,boot)
            best=None
            for seed in range(8):
                table,projection=fold(raw,mask,seed)
                sz=len(table.splitlines())//2
                if best is None or sz<best[0]:
                    best=(sz,seed,table,projection)
            sz,seed,table,pr=best;final=read_table(table,sz)
            squares(raw,final,pr,mask)
            q,pos,tape=startup(raw,boot)
            assert startup(final,boot)==(pr[q],pos,tape)
            bad=dict(final);w,dr,dst=bad[0,0];bad[0,0]=(1-w,dr,dst)
            try:squares(raw,bad,pr,mask)
            except AssertionError:pass
            else:raise AssertionError('changed write passed')
        except (ValueError,AssertionError,RuntimeError,StopIteration,IndexError) as e:
            print('layout',lay,'rejected',type(e).__name__,str(e)[:90],flush=True);continue
        receipt=dict(states=sz,raw=export(raw)[1],layout=lay,fold=seed,operations=len(word),
            covered=len(mask),windows=windows,sites=len(events),startup=boot,sha256=digest(table),
            registerDonor='ZF192 first 164 operations',corruptedWrite='rejected')
        (D/'native.tm').write_bytes(table)
        for name,obj in [('receipt',receipt),('projection',dict(rows=sorted(mask),projection=pr)),('program',dict(ast=ast,word=word))]:
            (D/(name+'.json')).write_text(json.dumps(obj,indent=2)+'\n')
        print(receipt,flush=True);accepted=True;break
    if not accepted:raise SystemExit('no valid layout')
