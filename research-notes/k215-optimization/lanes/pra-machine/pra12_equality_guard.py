"""Literal equality guard from checked max and guarded-shift constructions.
All cited source proofs are copied with their references, not made assumptions.
"""
from pathlib import Path
import json,sys
from pra12_max_identity import build_source,A,D,S,Arithmetic,BoundedMaxCompiler
from pra12_guarded_shift import guarded_shift
from pra12_boolean import NZ,ADD,MUL,EQ,Z
from pra12_compiler import Var,App,substitute
import pra12_equations as source
M=lambda x,y:App(MUL,x,y)
N=lambda x:App(NZ,x)

def append_source(p,rows):
    mapped={}
    for i,row in enumerate(rows):
        tag=row[0]
        if tag=='SYM':new=(tag,mapped[row[1]])
        elif tag=='TRANS':new=(tag,mapped[row[1]],mapped[row[2]])
        elif tag=='CONG':new=(*row[:3],tuple(mapped[j]for j in row[3]))
        elif tag=='SUBST':new=(tag,mapped[row[1]],*row[2:])
        elif tag=='GOODSTEIN':new=(*row[:5],*(mapped[j]for j in row[5:]))
        else:new=row
        mapped[i]=p.add(new)
    return mapped

def equality_guard(f,m):
    source.term(f,m);assert m>=1
    p,maxfacts,phi=build_source();x,y,z=Var(0),Var(1),Var(2);facts={}
    facts['literal_max_identity']=maxfacts['literal_max_identity']
    comm=p.common_update(A(x,y),A(y,x),S(Var(1)),2)
    facts['addition_commutative']=comm
    # Left distributivity: M(x+y,z)=M(x,z)+M(y,z).
    u,v,w=M(x,z),M(y,z),z
    shuffle=p.instance(maxfacts['addition_associative'],[u,v,w],3)
    swap=p.instance(comm,[v,w],3)
    shuffle=p.trans(shuffle,p.cong(ADD,[p.refl(u,3),swap],3))
    shuffle=p.trans(shuffle,p.sym(p.instance(maxfacts['addition_associative'],[u,w,v],3)))
    left=M(A(x,y),z);right=A(M(x,z),M(y,z));next_right=substitute(right,(S(x),y,z))
    right_step=p.trans(shuffle,p.sym(p.equal(next_right,A(A(u,w),v),3)))
    dist=p.common_update(left,right,A(Var(1),Var(3)),3,right_step=right_step)
    p.remember(dist);facts['multiplication_left_distributive']=dist
    assoc=p.common_update(M(M(x,y),z),M(x,M(y,z)),A(Var(1),M(Var(2),Var(3))),3)
    facts['multiplication_associative']=assoc
    e=N(A(x,y))
    abs_left=p.two_cases(M(e,N(x)),e);abs_right=p.two_cases(M(e,N(y)),e)
    facts['zero_sum_absorbs_left']=abs_left;facts['zero_sum_absorbs_right']=abs_right
    # Import the entire actual guarded-shift source proof for the supplied F.
    shift_src,shift_end,shift_data=guarded_shift(f,m)
    shift=append_source(p,shift_src.rows)[shift_end]
    facts['supplied_context_guarded_shift']=shift
    k=m+1;a,b=Var(0),Var(1);params=tuple(Var(i)for i in range(2,k))
    da,db=D(b,a),D(a,b);raw=N(A(da,db));eq=App(EQ,a,b)
    Fa=substitute(f,(a,*params));Fb=substitute(f,(b,*params))
    Fmaxa=substitute(f,(A(a,da),*params));Fmaxb=substitute(f,(A(b,db),*params))
    absorb_a=p.instance(abs_left,[da,db],k);absorb_b=p.instance(abs_right,[da,db],k)
    def collapse(n,t,absorb):
        # raw*(n*t)=(raw*n)*t=raw*t, by actual associativity and absorption.
        out=p.sym(p.instance(assoc,[raw,n,t],k))
        return p.trans(out,p.cong(MUL,[absorb,p.refl(t,k)],k))
    def scale_shift(zvalue,yvalue,Fmax,Fplain,absorb):
        actual=p.instance(shift,[zvalue,yvalue,*params],k)
        scaled=p.cong(MUL,[p.refl(raw,k),actual],k)
        out=p.trans(p.sym(collapse(N(zvalue),Fmax,absorb)),scaled)
        return p.trans(out,collapse(N(zvalue),Fplain,absorb))
    sa=scale_shift(da,a,Fmaxa,Fa,absorb_a);sb=scale_shift(db,b,Fmaxb,Fb,absorb_b)
    maxproof=p.instance(maxfacts['literal_max_identity'],[a,b],k)
    def congr_context(t,arguments):
        if t[0]=='var':return arguments[t[1]]
        fn,args=t[1:]
        return p.cong(fn,[congr_context(t0,arguments)for t0 in args],k)
    through=congr_context(f,[maxproof]+[p.refl(t,k)for t in params])
    assert p.values[through]==(k,Fmaxa,Fmaxb)
    bridge=p.cong(MUL,[p.refl(raw,k),through],k)
    raw_result=p.trans(p.sym(sa),p.trans(bridge,sb))
    eqdef=p.equal(eq,raw,k)
    result=p.trans(p.cong(MUL,[eqdef,p.refl(Fa,k)],k),raw_result)
    result=p.trans(result,p.sym(p.cong(MUL,[eqdef,p.refl(Fb,k)],k)))
    left,right=M(eq,Fa),M(eq,Fb)
    assert p.values[result]==(k,left,right)
    facts['literal_equality_guard']=result
    return p,facts,{'context_arity':m,'context':f,'left':left,'right':right,'max_accumulator':phi}

class GuardCompiler(BoundedMaxCompiler):
    def __init__(self):
        super().__init__()
        class LocalArena:
            def __init__(arena,old):arena.nodes=old.nodes;arena.ids=old.ids
            def put(arena,op,*xs):
                node=(op,*xs)
                if node not in arena.ids:
                    assert len(arena.nodes)<240000,'local equality-guard node cap'
                    arena.ids[node]=len(arena.nodes);arena.nodes.append(node)
                return arena.ids[node]
        self.a=LocalArena(self.a)
    def emit(self,row,value):
        if value in self.memo:return self.memo[value]
        assert len(self.rows)<200000,'local equality-guard proof cap'
        self.rows.append(row);self.values.append(value);self.memo[value]=len(self.rows)-1
        return len(self.rows)-1

def main():
    # Nontrivial supplied context with a free parameter; uniform constructor
    # accepts any well-formed PR term context without evaluating its meaning.
    f=App(ADD,App(MUL,Var(0),Var(0)),Var(1))
    p,facts,definitions=equality_guard(f,2);root=Path(__file__).parent
    source_artifact={'format':'PRA-equation-source-v1','proof':p.rows,'equations':p.values,'conclusions':facts,'definitions':definitions}
    (root/'pra12-equality-guard-source.json').write_text(json.dumps(source_artifact,separators=(',',':'))+'\n')
    report={'status':'PASS_EXACT_SOURCE_EQUALITY_GUARD','source_rows':len(p.rows),'source_bytes':(root/'pra12-equality-guard-source.json').stat().st_size,'facts':list(facts)}
    if '--compile' in sys.argv:
        target=GuardCompiler();compiled=target.compile(p.rows)
        definitions.update(source_rows=p.rows,source_equations=p.values,conclusion_source_lines=facts)
        report['compiled']=target.save(root/'pra12-equality-guard.json',{name:compiled[i]for name,i in facts.items()},definitions)
    (root/'pra12-equality-guard-report.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
if __name__=='__main__':main()
