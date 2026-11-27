"""Focused quotient-equality proof, with every rewrite proved in frozen20."""
from pathlib import Path
import json,gzip
from sum_box import Box,HERE

class Equality(Box):
    def __init__(self):
        self.boolean_bound=None;self.boolean_n3=None;self.diagonal_fact=None
        super().__init__()
        self.a.limit=500000;self.proof_limit=500000
        raw=self.truth_identity(self.C(self.SUB,self.P(self.boolean(0),self.one)),self.Z,1)
        bound=self.inst(raw,self.P(self.I,self.Z))
        raw=self.truth_identity(self.neg(self.neg(self.boolean(0))),self.boolean(0),1)
        n3=self.inst(raw,self.P(self.I,self.Z))
        diag=self.import_facts(HERE/'sum-fragments.json',['subtraction_diagonal'])['subtraction_diagonal']
        self.boolean_bound=bound;self.boolean_n3=n3;self.diagonal_fact=diag;self.norm_cache={}
    def get_neg(self,t):
        node=self.a.nodes[t]
        if node[0]=='C' and node[1]==self.SUB:
            pair=self.a.nodes[node[2]]
            if pair[0]=='P' and pair[1]==self.one:return pair[2]
        return None
    def normalize(self,t):
        out=super().normalize(t)
        if self.boolean_bound is None:return out
        v=self.eq(out)[1];node=self.a.nodes[v];rewrite=None
        if node[0]=='C' and node[1] in (self.ADD,self.SUB):
            pair=self.a.nodes[node[2]]
            if pair[0]=='P':
                a,b=pair[1:]
                if node[1]==self.ADD and a==self.Z:rewrite=self.inst(self.zero_left,b)
                elif node[1]==self.SUB:
                    if a==b:rewrite=self.inst(self.diagonal_fact,a)
                    elif b==self.one:
                        raw=self.get_neg(a)
                        if raw is not None:rewrite=self.inst(self.boolean_bound,raw)
        inner=self.get_neg(v)
        if rewrite is None and inner is not None:
            mid=self.get_neg(inner)
            raw=self.get_neg(mid) if mid is not None else None
            if raw is not None:rewrite=self.inst(self.boolean_n3,raw)
        if rewrite is not None:
            out=self.trans(out,rewrite)
            out=self.trans(out,self.normalize(self.eq(out)[1]))
            self.norm_cache[t]=out
        return out
    def eqfn(self,a,b):return self.nn(self.mismatch(a,b))
    def coord_cases(self,i,f,base,step):
        order=[i]+[j for j in range(3) if j!=i]
        forward=[None]*3
        for slot,original in enumerate(order):forward[original]=self.coords[slot]
        perm=self.pack3(forward)
        inverse=self.pack3([self.coords[j] for j in order])
        fp=self.cp(f,perm)
        bp=self.align(self.inst(base,self.cp(perm,self.B)),self.C(fp,self.B),self.C(self.Z,self.B))
        sp=self.align(self.inst(step,perm),self.C(fp,self.T),self.C(self.Z,self.T))
        result=self.cases(fp,self.Z,bp,sp)
        return self.align(self.inst(result,inverse),f,self.Z)
    def finite_zero(self,f,indices):
        if not indices:return self.prove(f,self.Z)
        i,*tail=indices
        base=self.finite_zero(self.cp(f,self.zeros[i]),tail)
        step=self.finite_zero(self.cp(f,self.incs[i]),tail)
        return self.coord_cases(i,f,base,step)

def main():
    p=Equality();a,b,c=p.coords
    f=p.aa(p.eqfn(a,b),p.aa(p.eqfn(b,c),p.nn(p.eqfn(a,c))))
    faces=[]
    for i in range(3):
        face=p.finite_zero(p.cp(f,p.zeros[i]),[j for j in range(3) if j!=i])
        faces.append(p.align(face,p.C(f,p.zeros[i]),p.Z))
    all_inc=p.pack3([p.cp(p.S,x) for x in p.coords])
    joint=p.prove(p.C(f,all_inc),f)
    result=p.zero_triple(f,faces,joint)
    # Freeze a literal fully expanded endpoint, without relying on a normalizer
    # in the independent verifier's statement reconstruction.
    def eq(a,b):return p.C(p.N,p.mismatch(a,b))
    def conjunction(a,b):return p.C(p.SUB,p.P(a,p.C(p.N,b)))
    target=conjunction(eq(a,b),conjunction(eq(b,c),p.C(p.N,eq(a,c))))
    result=p.align(result,target,p.Z)
    goal=p.E(target,p.Z)
    # Retain only actual dependencies of this endpoint. This is deletion of
    # unused proof lines, not proof compression by assumed lemmas.
    live=set();todo=[result]
    while todo:
        i=todo.pop()
        if i in live:continue
        live.add(i)
        if p.rows[i][0]=='MP':todo.extend(p.rows[i][1:])
    keep=set();todo=[p.Z,p.S,p.L,p.R,p.ADD,p.SUB,p.EXP,p.I,p.B,p.T,p.one,p.N,goal]
    for i in live:
        todo.append(p.values[i])
        if p.rows[i][0]=='AX':todo.extend(p.rows[i][2:])
    while todo:
        i=todo.pop()
        if i in keep:continue
        keep.add(i);op,*xs=p.a.nodes[i]
        if op in ('C','P','SUM','E','Imp'):todo.extend(xs)
    nmap={old:new for new,old in enumerate(sorted(keep))}
    rmap={old:new for new,old in enumerate(sorted(live))}
    nodes=[];rows=[]
    for i in sorted(keep):
        op,*xs=p.a.nodes[i]
        nodes.append([op,*([nmap[x] for x in xs] if op in ('C','P','SUM','E','Imp') else xs)])
    for i in sorted(live):
        row=p.rows[i]
        rows.append(['AX',row[1],*(nmap[x] for x in row[2:])] if row[0]=='AX' else ['MP',rmap[row[1]],rmap[row[2]]])
    cert={'format':'efa-sum-symbolic-AX-MP-v1','nodes':nodes,'proof':rows,
        'schemas':20,'extra_axioms':[],
        'conclusions':{'equality_transitivity':{'line':rmap[result],'formula':nmap[goal]}}}
    raw=(json.dumps(cert,separators=(',',':'))+'\n').encode('ascii')
    assert len(raw)<16000000,'bounded certificate size cap'
    stored=gzip.compress(raw,mtime=0)
    (HERE/'sum-equality-transitivity.json.gz').write_bytes(stored)
    print({'generated_nodes':len(p.a.nodes),'generated_lines':len(p.rows),
        'retained_nodes':len(nodes),'retained_lines':len(rows),'json_bytes':len(raw),'gzip_bytes':len(stored)})

if __name__=='__main__':main()
