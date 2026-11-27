"""Iteration PRA with redundant explicit pairing-eta row removed."""
from pra_iter_emitter import *
axioms13=axioms13[:5]+axioms13[6:]
if __name__=='__main__':
 m,p=measure(axioms13)
 out={'status':'ITERATION_12_EMITTER_ONLY','target':5,'metrics':m}
 d=Path(__file__).parent
 (d/'pra-iter12-emitter-metrics.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
 (d/'pra-iter12-axioms.json').write_text(json.dumps(axioms13,indent=2)+'\n',encoding='utf-8')
 print(json.dumps(out,indent=2))
