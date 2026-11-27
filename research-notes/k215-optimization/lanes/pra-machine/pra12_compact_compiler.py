"""Bounded in-memory AX/MP reachability compaction between complete source rows.
No inference changes: only unused proof branches and expression nodes are removed.
The unchanged GuardCompiler caps still apply to every intermediate construction.
"""
from pra12_equality_guard import GuardCompiler
import pra12_equations as source


class CompactCompiler(GuardCompiler):
    def __init__(self):super().__init__();self.compactions=[]
    def compact(self,roots):
        old_rows,old_nodes=len(self.rows),len(self.a.nodes)
        keep=set();pending=list(roots)
        while pending:
            i=pending.pop();assert type(i)is int and 0<=i<len(self.rows)
            if i in keep:continue
            keep.add(i);row=self.rows[i]
            assert row[0]in('AX','MP')
            if row[0]=='MP':pending.extend(row[1:])
        nodekeep=set();pending=[getattr(self,n)for n in('Z','S','L','R','I','B','T')]
        for i in keep:
            pending.append(self.values[i])
            if self.rows[i][0]=='AX':pending.extend(self.rows[i][2:])
        while pending:
            i=pending.pop()
            if i in nodekeep:continue
            nodekeep.add(i);op,*xs=self.a.nodes[i]
            if op in('C','P','It','E','Imp'):pending.extend(xs)
        node_map={i:j for j,i in enumerate(sorted(nodekeep))}
        nodes=[]
        for i in sorted(nodekeep):
            op,*xs=self.a.nodes[i]
            nodes.append((op,*(node_map[x]for x in xs))if op in('C','P','It','E','Imp')else tuple(self.a.nodes[i]))
        proof_map={i:j for j,i in enumerate(sorted(keep))};rows=[];values=[]
        for i in sorted(keep):
            row=self.rows[i]
            rows.append(['AX',row[1],*(node_map[x]for x in row[2:])]if row[0]=='AX'else['MP',*(proof_map[x]for x in row[1:])])
            values.append(node_map[self.values[i]])
        for name in('Z','S','L','R','I','B','T'):setattr(self,name,node_map[getattr(self,name)])
        self.a.nodes=nodes;self.a.ids={x:i for i,x in enumerate(nodes)}
        self.rows=rows;self.values=values;self.memo={v:i for i,v in enumerate(values)}
        self.cart_cache={};self.functions={};self.recurrence_cache={}
        self.compactions.append({'old_rows':old_rows,'new_rows':len(rows),'old_nodes':old_nodes,'new_nodes':len(nodes)})
        return [proof_map[i]for i in roots]
    def compile(self,rows,final_roots=None):
        source_values=source.check(rows);self.source_rows=rows;self.source_values=source_values;out=[];threshold=120000;node_threshold=205000
        if final_roots is None:final_roots=[len(rows)-1]
        last_use={i:i for i in range(len(rows))}
        for j,row in enumerate(rows):
            tag=row[0]
            refs=row[1:2]if tag in('SYM','SUBST')else row[1:3]if tag=='TRANS'else row[3]if tag=='CONG'else row[5:8]if tag=='GOODSTEIN'else()
            for i in refs:last_use[i]=max(last_use[i],j)
        for i in final_roots:last_use[i]=len(rows)
        for source_index,(row,want)in enumerate(zip(rows,source_values)):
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
                assert tag=='GOODSTEIN';_,k,f,g,w,i,j,l=row
                proof=self.goodstein(k,f,g,w,[out[q]for q in(i,j,l)])
            k,a,b=want
            assert self.eq(proof)==(self.term(a,k),self.term(b,k)),('wrong compiled source endpoint',tag)
            out.append(proof)
            if len(self.rows)>=threshold or len(self.a.nodes)>=node_threshold:
                before=len(self.rows)
                live=[i for i in range(len(out))if last_use[i]>source_index]
                remapped=self.compact([out[i]for i in live])
                out=[None]*len(out)
                for i,value in zip(live,remapped):out[i]=value
                assert not(len(self.rows)>=195000 and before-len(self.rows)<1000),'irreducible proof near fixed cap'
                assert len(self.a.nodes)<235000,'irreducible node graph near fixed cap'
                threshold=min(195000,max(120000,len(self.rows)+40000))
                node_threshold=min(235000,max(205000,len(self.a.nodes)+40000))
        return out
