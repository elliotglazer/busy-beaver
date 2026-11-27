"""An actual source induction proof, compiled with all premise proofs present."""
from pathlib import Path
import json
from pra12_equation_compiler import EquationCompiler
from pra12_compiler import Zero,Succ,Proj,Comp,Rec,Var,App

def example_rows():
    x=Var(0);h=Comp(2,Succ,Proj(2,1));count=Rec(Zero(0),h);f=App(count,x)
    args=(x,f)
    return[
       ('REC0',1,count,()),
       ('RECS',2,count,x,()),
       ('DEF',2,h,args),
       ('DEF',2,Proj(2,1),args),
       ('CONG',2,Succ,(3,)),
       ('TRANS',2,4),
       ('TRANS',1,5),
       ('REFL',2,App(Succ,x)),
       ('GOODSTEIN',2,f,x,App(Succ,Var(1)),0,6,7),
       ('SUBST',8,1,(x,App(Zero(0)))),
    ]

def main():
    p=EquationCompiler();rows=example_rows();proofs=p.compile(rows)
    facts={f'source_line_{i}':v for i,v in enumerate(proofs)}
    # Exercise the recursive context-tail case independently with arbitrary F,G.
    F,G=p.V('F_context'),p.V('G_context')
    facts.update(context4_base=p.base_context(4),context4_step=p.step_context(4),context4_update_F=p.update_context(4,F),context4_update_G=p.update_context(4,G))
    defs={'source_rows':rows,'source_equations':p.source_values,'induction_source_line':8,'unary_source_line':9}
    result=p.save(Path(__file__).with_name('pra12-goodstein-adapter.json'),facts,defs)
    result['source_lines']=len(rows);result['induction_source_line']=8
    result['scope']='All nine source proof rules implemented; source induction proves count(n)=n with no premises. Classical first-order translation and kernel formalization remain separate.'
    Path(__file__).with_name('pra12-goodstein-adapter-report.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
