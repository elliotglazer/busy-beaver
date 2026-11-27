"""Uniform literal guarded-shift proof for a supplied PR term context.
Only fixed small arithmetic templates are normalized. The supplied context F
is traversed for congruence, never evaluated or normalized.
"""
from pathlib import Path
import json
from pra12_boolean import SourceProof,NZ,ADD,MUL,Z,O
from pra12_compiler import Comp,Proj,Var,App,Succ,substitute
from pra12_equation_compiler import EquationCompiler
import pra12_equations as source

# Keep the existing ADD symbol and prove its right-zero law explicitly.
PLUS=ADD

def guarded_shift(f,m):
    source.term(f,m);assert m>=1
    k=m+1;p=SourceProof(k)
    # Fixed small template proofs, in one-variable contexts, with no F supplied.
    v=Var(0)
    nz0=p.normal_equation(App(NZ,Z),O,1)
    nzs=p.normal_equation(App(NZ,App(Succ,v)),Z,1)
    mul0=p.normal_equation(App(MUL,Z,v),Z,1)
    mul1=p.normal_equation(App(MUL,O,v),v,1)
    # ADD recurses on its first argument, so ADD(y,0)=y needs an actual
    # induction proof. Its update is successor of the previous value.
    add_right=App(ADD,v,Z)
    ab=p.normal_equation(App(ADD,Z,Z),Z,1)
    ast=p.normal_equation(App(ADD,App(Succ,v),Z),App(Succ,add_right),2)
    ar=p.refl(App(Succ,v),2)
    ag=p.add(('GOODSTEIN',2,add_right,v,App(Succ,Var(1)),ab,ast,ar))
    plus0=p.add(('SUBST',ag,1,(v,Z)))
    fixed=(nz0,nzs,mul0,mul1,plus0)
    def instance(line,t,ctx):return p.add(('SUBST',line,ctx,(t,)))
    def congr(desc,refs,ctx):return p.add(('CONG',ctx,desc,tuple(refs)))
    def through_context(t,arguments,ctx):
        if t[0]=='var':return arguments[t[1]]
        desc,args=t[1:]
        return congr(desc,[through_context(a,arguments,ctx)for a in args],ctx)
    left_args=(App(PLUS,Var(1),Var(0)),*(Var(i)for i in range(2,k)))
    right_args=(Var(1),*(Var(i)for i in range(2,k)))
    fl,fr=substitute(f,left_args),substitute(f,right_args)
    guard=App(NZ,Var(0));left=App(MUL,guard,fl);right=App(MUL,guard,fr)
    base_sub=(Z,*(Var(i)for i in range(k-1)))
    base_left,base_right=substitute(left,base_sub),substitute(right,base_sub)
    fbl,fbr=substitute(fl,base_sub),substitute(fr,base_sub)
    nz_base=instance(nz0,Z,k-1)
    fcong=through_context(f,[instance(plus0,Var(0),k-1)]+[p.refl(Var(i),k-1)for i in range(1,m)],k-1)
    assert p.values[fcong]==(k-1,fbl,fbr)
    bl=congr(MUL,[nz_base,p.refl(fbl,k-1)],k-1)
    bl=p.trans(bl,instance(mul1,fbl,k-1));bl=p.trans(bl,fcong)
    br=congr(MUL,[nz_base,p.refl(fbr,k-1)],k-1)
    br=p.trans(br,instance(mul1,fbr,k-1))
    base=p.trans(bl,p.sym(br));assert p.values[base]==(k-1,base_left,base_right)
    step_sub=(App(Succ,Var(0)),*(Var(i)for i in range(1,k)))
    step_left,step_right=substitute(left,step_sub),substitute(right,step_sub)
    fsl,fsr=substitute(fl,step_sub),substitute(fr,step_sub)
    nz_step=instance(nzs,Var(0),k)
    sl=congr(MUL,[nz_step,p.refl(fsl,k)],k);sl=p.trans(sl,instance(mul0,fsl,k))
    sr=congr(MUL,[nz_step,p.refl(fsr,k)],k);sr=p.trans(sr,instance(mul0,fsr,k))
    step=p.trans(sl,p.sym(sr));assert p.values[step]==(k,step_left,step_right)
    # Update context is (index, previous, y, remaining F parameters).
    # It ignores previous, so both update substitutions are exactly step_left.
    update=substitute(step_left,(Var(0),*(Var(i)for i in range(2,k+1))))
    first_step=p.refl(step_left,k)
    end=p.add(('GOODSTEIN',k,left,right,update,base,first_step,step))
    assert p.values[end]==(k,left,right)
    return p,end,{'context_arity':m,'context':f,'plus':PLUS,'left':left,'right':right,'base_source_line':base,'successor_source_line':step,'endpoint_source_line':end,'fixed_arithmetic_source_lines':fixed}

def main():
    f=App(ADD,App(MUL,Var(0),Var(0)),Var(1)) # F(u,a)=u*u+a.
    source_proof,end,definition=guarded_shift(f,2)
    p=EquationCompiler();proofs=p.compile(source_proof.rows)
    facts={'guarded_shift':proofs[end],'zero_case':proofs[definition['base_source_line']],'successor_case':proofs[definition['successor_source_line']]}
    definition.update(source_rows=source_proof.rows,source_equations=source_proof.values)
    result=p.save(Path(__file__).with_name('pra12-guarded-shift.json'),facts,definition)
    result.update(source_lines=len(source_proof.rows),scope='Literal guarded shift for F(u,a)=u*u+a. Uniform source constructor traverses supplied F only for congruence. No quotient equality, assumed guarded substitution or numerical sequence code.')
    Path(__file__).with_name('pra12-guarded-shift-report.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
