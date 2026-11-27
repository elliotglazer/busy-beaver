"""Compile the exact equation calculus into the unchanged twelve schemas.
GOODSTEIN transports its three actual source premise proofs and splices them
into the previously checked derived-rule certificate. There are no PREM source rules.
"""
from pathlib import Path
import json
from pra12_compiler import Compiler,Zero,Succ,Proj,Comp,Rec,Var,App,arity
import pra12_equations as source

class EquationCompiler(Compiler):
    def base_tuple(self,a):
        return self.trans(self.distro(self.Z,self.I,a),self.pair_cong(self.ax(2,a),self.left_id(a)))
    def step_tuple(self,n,a):
        v=self.P(n,a)
        left=self.trans(self.ax(0,self.S,self.L,v),self.right(self.S,self.ax(3,n,a)))
        return self.trans(self.distro(self.C(self.S,self.L),self.R,v),self.pair_cong(left,self.ax(4,n,a)))
    def update_tuple(self,f,n,a):
        v=self.P(n,a)
        inner=self.trans(self.distro(f,self.R,v),self.pair_cong(self.refl(self.C(f,v)),self.ax(4,n,a)))
        return self.trans(self.distro(self.L,self.P(f,self.R),v),self.pair_cong(self.ax(3,n,a),inner))
    def definition(self,k,f,args):
        n=arity(f);compiled=[self.term(t,k)for t in args];a=self.tuple(compiled)
        if f[0]=='zero':return self.refl(self.Z)if n==0 else self.ax(2,a)
        if f[0]=='proj':return self.projection_rule(compiled,f[2])
        assert f[0]=='comp'
        if n==0:return self.composition_equation(f)
        g=self.function(f[2]);fs=[self.function(t)for t in f[3]]
        return self.trans(self.ax(0,g,self.tuple(fs),a),self.right(g,self.tuple_composition(fs,a)))
    def base_definition(self,k,f,args):
        n=arity(f)-1;base,_=self.recurrence(f)
        if n==0:return base
        a=self.tuple([self.term(t,k)for t in args]);fcode=self.function(f)
        out=self.right(fcode,self.sym(self.base_tuple(a)))
        out=self.trans(out,self.sym(self.ax(0,fcode,self.B,a)))
        return self.trans(out,self.left(base,a))
    def step_definition(self,k,f,t,args):
        n=arity(f)-1;_,step=self.recurrence(f)
        fcode=self.function(f);h=self.function(f[2]);nc=self.term(t,k)
        if n==0:
            out=self.sym(self.ax(0,fcode,self.S,nc))
            out=self.trans(out,self.left(step,nc))
            out=self.trans(out,self.ax(0,h,self.P(self.I,fcode),nc))
            distribute=self.trans(self.distro(self.I,fcode,nc),self.pair_cong(self.left_id(nc),self.refl(self.C(fcode,nc))))
            return self.trans(out,self.right(h,distribute))
        a=self.tuple([self.term(x,k)for x in args]);v=self.P(nc,a)
        out=self.right(fcode,self.sym(self.step_tuple(nc,a)))
        out=self.trans(out,self.sym(self.ax(0,fcode,self.T,v)))
        out=self.trans(out,self.left(step,v))
        out=self.trans(out,self.ax(0,h,self.D(fcode),v))
        return self.trans(out,self.right(h,self.update_tuple(fcode,nc,a)))
    def tail_context(self,k):
        assert k>=2
        if k==2:return self.refl(self.R)
        ps=[self.projection(k-1,i)for i in range(k-1)]
        out=self.sym(self.tuple_composition(ps,self.R))
        out=self.trans(out,self.left(self.tuple_eta(k-1),self.R))
        out=self.trans(out,self.left_id(self.R))
        assert self.eq(out)==(self.tuple([self.projection(k,i)for i in range(1,k)]),self.R)
        return out
    def base_context(self,k):
        assert k>=2
        return self.pair_cong(self.refl(self.Z),self.tuple_eta(k-1))
    def step_context(self,k):
        return self.pair_cong(self.refl(self.C(self.S,self.L)),self.tail_context(k))
    def update_context(self,k,f):
        return self.pair_cong(self.refl(self.L),self.pair_cong(self.refl(f),self.tail_context(k)))
    def import_goodstein(self,f,g,w,premises):
        cert=json.loads(Path(__file__).with_name('pra12-goodstein-calibration.json').read_text())
        assert len(premises)==3 and cert['axiom_schemas']==12 and cert['extra_axioms']==[]
        assert len(cert['premises'])==3
        nodes={};lines={}
        for i,(op,*xs)in enumerate(cert['nodes']):
            if op=='parameter':out={'F':f,'G':g,'W':w}[xs[0]]
            elif op in('Z','S','L','R'):out=getattr(self,op)
            else:out=self.a.put(op,*(nodes[x]for x in xs))
            nodes[i]=out
        for j,line in enumerate(premises):
            assert type(line)is int and 0<=line<len(self.values),'missing premise proof'
            assert self.values[line]==nodes[cert['premises'][j]],'wrong actual Goodstein premise'
        for i,row in enumerate(cert['proof']):
            if row[0]=='AX':lines[i]=self.ax(row[1],*(nodes[x]for x in row[2:]))
            elif row[0]=='MP':lines[i]=self.mp(lines[row[1]],lines[row[2]])
            else:
                assert row[0]=='PREM' and len(row)==2 and 0<=row[1]<3
                lines[i]=premises[row[1]]
        endpoint=cert['conclusions']['ordinary_goodstein_conclusion']
        result=lines[endpoint['line']]
        assert self.eq(result)==(f,g) and self.values[result]==nodes[endpoint['formula']]
        return result
    def goodstein(self,k,f,g,w,premises):
        assert k>=2 and len(premises)==3
        F,G,W=self.term(f,k),self.term(g,k),self.term(w,k+1)
        z=App(Zero(0));base=(z,*(Var(i)for i in range(k-1)))
        step=(App(Succ,Var(0)),*(Var(i)for i in range(1,k)))
        into_f=(Var(0),f,*(Var(i)for i in range(1,k)))
        into_g=(Var(0),g,*(Var(i)for i in range(1,k)))
        expected=source.goodstein_premises(k,f,g,w)
        for line,(ctx,a,b)in zip(premises,expected):
            assert type(line)is int and 0<=line<len(self.values),'missing source premise proof'
            assert self.eq(line)==(self.term(a,ctx),self.term(b,ctx)),'wrong source premise proof'
        def transport(line,ls,rs,ln,rn):
            out=self.trans(self.sym(ln),self.sym(ls))
            out=self.trans(out,line);out=self.trans(out,rs)
            return self.trans(out,rn)
        bc,sc=self.base_context(k),self.step_context(k)
        fc,gc=self.update_context(k,F),self.update_context(k,G)
        p0=transport(premises[0],self.substitution_rule(f,k,base,k-1),self.substitution_rule(g,k,base,k-1),self.right(F,bc),self.right(G,bc))
        p1=transport(premises[1],self.substitution_rule(f,k,step,k),self.substitution_rule(w,k+1,into_f,k),self.right(F,sc),self.right(W,fc))
        p2=transport(premises[2],self.substitution_rule(w,k+1,into_g,k),self.substitution_rule(g,k,step,k),self.right(W,gc),self.right(G,sc))
        assert self.eq(p0)==(self.C(F,self.B),self.C(G,self.B))
        assert self.eq(p1)==(self.C(F,self.T),self.C(W,self.D(F)))
        assert self.eq(p2)==(self.C(W,self.D(G)),self.C(G,self.T))
        return self.import_goodstein(F,G,W,[p0,p1,p2])
    def compile(self,rows):
        source_values=source.check(rows);self.source_rows=rows;self.source_values=source_values;out=[]
        for row,want in zip(rows,source_values):
            tag=row[0]
            if tag=='REFL':_,k,t=row;proof=self.refl(self.term(t,k))
            elif tag=='SYM':proof=self.sym(out[row[1]])
            elif tag=='TRANS':proof=self.trans(out[row[1]],out[row[2]])
            elif tag=='CONG':
                _,k,f,refs=row
                proof=self.right(self.function(f),self.tuple_cong([out[i]for i in refs]))if refs else self.refl(self.function(f))
            elif tag=='SUBST':
                _,i,l,sigma=row;k,a,b=source_values[i]
                valuation=self.tuple([self.term(t,l)for t in sigma])
                left=self.substitution_rule(a,k,sigma,l);right=self.substitution_rule(b,k,sigma,l)
                proof=self.trans(left,self.trans(self.left(out[i],valuation),self.sym(right)))
            elif tag=='DEF':proof=self.definition(*row[1:])
            elif tag=='REC0':proof=self.base_definition(*row[1:])
            elif tag=='RECS':proof=self.step_definition(*row[1:])
            else:
                assert tag=='GOODSTEIN'
                _,k,f,g,w,i,j,l=row
                proof=self.goodstein(k,f,g,w,[out[q]for q in(i,j,l)])
            k,a,b=want
            assert self.eq(proof)==(self.term(a,k),self.term(b,k)),('wrong compiled source endpoint',tag)
            out.append(proof)
        return out

def example_rows():
    x,y=Var(0),Var(1);q=Proj(2,0);f=Comp(2,Succ,q)
    count=Rec(Zero(0),Comp(2,Succ,Proj(2,1)))
    add=Rec(Proj(1,0),Comp(3,Succ,Proj(3,1)))
    one=Comp(0,Succ,Zero(0))
    return[
      ('DEF',2,q,(x,y)),
      ('CONG',2,Succ,(0,)),
      ('DEF',2,f,(x,y)),
      ('TRANS',2,1),
      ('SYM',3),
      ('REFL',2,App(Succ,x)),
      ('TRANS',5,4),
      ('SYM',6),
      ('SUBST',7,1,(App(Zero(0)),x)),
      ('DEF',1,Zero(2),(x,x)),
      ('DEF',1,one,()),
      ('CONG',1,one,()),
      ('REC0',1,count,()),
      ('RECS',1,count,x,()),
      ('REC0',2,add,(y,)),
      ('RECS',2,add,x,(y,)),
    ]

def main():
    p=EquationCompiler();rows=example_rows();compiled=p.compile(rows)
    facts={f'source_line_{i}':v for i,v in enumerate(compiled)}
    definitions={'source_rows':rows,'source_equations':p.source_values,'numeric_example_source_line':8}
    result=p.save(Path(__file__).with_name('pra12-equation-example.json'),facts,definitions)
    result['source_lines']=len(rows);result['source_rules_used']=sorted(set(r[0]for r in rows))
    result['scope']='This example covers all eight noninduction source rules. The separate Goodstein example checks induction. No first-order proof translation claimed.'
    Path(__file__).with_name('pra12-equation-example-report.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
