"""Equivalent iteration variant: shorter defining equation and uniqueness."""
from pra_emitter import *
axioms13=axioms13[:]
axioms13[7]=('iter_step',E(C(Rec(a,b),step),C(b,Rec(a,b))))
axioms13[12]=('iter_unique',Imp(E(C(a,base),b),Imp(E(C(a,step),C(c,a)),E(a,Rec(b,c)))))
if __name__=='__main__':
 m,p=measure(axioms13)
 out={'status':'ITERATION_EMITTER_ONLY','target':5,'metrics':m}
 d=Path(__file__).parent
 (d/'pra-iter-emitter-metrics.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
 (d/'pra-iter-axioms.json').write_text(json.dumps(axioms13,indent=2)+'\n',encoding='utf-8')
 print(json.dumps(out,indent=2))
