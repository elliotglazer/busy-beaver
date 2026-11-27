"""An actual source induction proof, compiled with all premise proofs present."""
from pathlib import Path
import json
from pra12_equation_compiler import EquationCompiler
from pra12_compiler import Zero,Succ,Proj,Comp,Rec,Var,App

def example_rows():
    x,y=Var(0),Var(1);h=Comp(3,Succ,Proj(3,1));count=Rec(Zero(1),h);f=App(count,x,y)
    args=(x,f,y)
    return[
       ('REC0',1,count,(x,)),('DEF',1,Zero(1),(x,)),('TRANS',0,1),
       ('RECS',2,count,x,(y,)),('DEF',2,h,args),('DEF',2,Proj(3,1),args),
       ('CONG',2,Succ,(5,)),('TRANS',4,6),('TRANS',3,7),
       ('REFL',2,App(Succ,x)),
       ('GOODSTEIN',2,f,x,App(Succ,Var(1)),2,8,9),
       ('SUBST',10,1,(x,App(Zero(0)))),
    ]

def main():
    p=EquationCompiler();rows=example_rows();proofs=p.compile(rows)
    facts={f'source_line_{i}':v for i,v in enumerate(proofs)}
    # Exercise the recursive context-tail case independently with arbitrary F,G.
    F,G=p.V('F_context'),p.V('G_context')
    facts.update(context4_base=p.base_context(4),context4_step=p.step_context(4),context4_update_F=p.update_context(4,F),context4_update_G=p.update_context(4,G))
    defs={'source_rows':rows,'source_equations':p.source_values,'induction_source_line':10,'unary_source_line':11}
    result=p.save(Path(__file__).with_name('pra12-goodstein-parameter.json'),facts,defs)
    result['source_lines']=len(rows);result['induction_source_line']=10
    result['scope']='All nine source proof rules implemented; source induction proves count(n,p)=n with no premises. Classical first-order translation and kernel formalization remain separate.'
    Path(__file__).with_name('pra12-goodstein-parameter-report.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
