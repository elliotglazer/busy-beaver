"""Independent replay against the actual twelve emitted symbolic formulas.
Does not import the proof generator or its rewriting functions.
"""
from pathlib import Path
import json,hashlib,copy
import pra_iter12_emitter as emitted

class Check:
    def __init__(self,cert):
        self.cert=cert;self.nodes=[];self.lookup={};self.sort=[];self.depth=[]
        for node in cert['nodes']:
            op,*args=node
            if op in('Z','S','L','R'):assert not args;sort='term';depth=0
            elif op=='parameter':assert len(args)==1 and isinstance(args[0],str);sort='term';depth=0
            else:
                assert op in('C','P','It','E','Imp') and len(args)==2
                assert all(type(x)is int and 0<=x<len(self.nodes)for x in args)
                needed='formula'if op=='Imp'else'term';assert all(self.sort[x]==needed for x in args)
                sort='formula'if op in('E','Imp')else'term';depth=1+max(self.depth[x]for x in args)
            key=tuple(node);assert key not in self.lookup
            self.lookup[key]=len(self.nodes);self.nodes.append(key);self.sort.append(sort);self.depth.append(depth)
    def put(self,op,*xs):
        node=(op,*xs)
        assert node in self.lookup,('missing expected expression',node)
        return self.lookup[node]
    def C(self,a,b):return self.put('C',a,b)
    def P(self,a,b):return self.put('P',a,b)
    def E(self,a,b):return self.put('E',a,b)
    def Imp(self,a,b):return self.put('Imp',a,b)
    def It(self,a,b):return self.put('It',a,b)
    def schema(self,i,a,b,c):
        assert type(i)is int and 0<=i<12
        env={'a':a,'b':b,'c':c};constants={'0':'Z','1':'S','5':'L','9':'R'}
        def rec(t):
            if isinstance(t,str):return env[t]if t in env else self.put(constants[t])
            tag,x,y=t;return self.put({'C':'C','P':'P','R':'It','I':'Imp','E':'E'}[tag],rec(x),rec(y))
        return rec(emitted.axioms13[i][1])
    def endpoints(self,kind):
        Z,S,L,R=(self.put(x)for x in('Z','S','L','R'));C,P,E,It=self.C,self.P,self.E,self.It
        I=P(L,R);B=P(Z,I);T=P(C(S,L),R);D=lambda f:P(L,P(f,R))
        if kind=='recursion':
            g,h=self.put('parameter','g'),self.put('parameter','h')
            init=P(Z,P(g,I));advance=P(C(S,L),P(h,C(R,R)));state=It(init,advance);result=C(C(L,R),state)
            expected={'index_preserved':E(C(L,state),L),'parameter_preserved':E(C(C(R,R),state),R),'state_reconstruction':E(state,D(result)),'ordinary_recursion_base':E(C(result,B),g),'ordinary_recursion_step':E(C(result,T),C(h,D(result)))}
            premises=[];definitions={'g':g,'h':h,'init':init,'advance':advance,'state':state,'ordinary_recursion_result':result}
        else:
            f,g,w=(self.put('parameter',n)for n in('F','G','W'))
            premises=[E(C(f,B),C(g,B)),E(C(f,T),C(w,D(f))),E(C(w,D(g)),C(g,T))]
            init=P(Z,P(C(g,B),I));advance=P(C(S,L),P(w,C(R,R)))
            expected={'ordinary_goodstein_conclusion':E(f,g)};definitions={'F':f,'G':g,'W':w,'init':init,'advance':advance}
        assert self.cert['premises']==premises and self.cert['definitions']==definitions
        return expected,premises
    def verify(self,kind):
        cert=self.cert;assert cert['axiom_schemas']==12 and cert['extra_axioms']==[]
        expected,premises=self.endpoints(kind);values=[];used=set()
        for i,row in enumerate(cert['proof']):
            if row[0]=='AX':
                assert len(row)==5
                assert all(type(x)is int and 0<=x<len(self.nodes)and self.sort[x]=='term'for x in row[2:])
                value=self.schema(*row[1:]);used.add(row[1])
            elif row[0]=='MP':
                assert len(row)==3 and all(type(j)is int and 0<=j<i for j in row[1:])
                major=self.nodes[values[row[1]]];assert major[0]=='Imp'and major[1]==values[row[2]]
                value=major[2]
            else:
                assert row[0]=='PREM'and len(row)==2 and 0<=row[1]<len(premises)
                value=premises[row[1]]
            values.append(value)
        assert set(cert['conclusions'])==set(expected)
        for name,want in expected.items():
            end=cert['conclusions'][name];assert values[end['line']]==end['formula']==want
        return {'proof_rows':len(values),'nodes':len(self.nodes),'max_expression_depth':max(self.depth),'axiom_indices_used':sorted(used),'declared_premises':len(premises),'conclusions':list(expected)}

def main():
    root=Path(__file__).parent;out=[]
    for kind in('recursion','goodstein'):
        path=root/('pra12-'+kind+'-calibration.json');cert=json.loads(path.read_text());check=Check(cert);result=check.verify(kind)
        bad=copy.deepcopy(cert);last=max(i for i,row in enumerate(bad['proof'])if row[0]=='MP');bad['proof'][last][2]=last
        try:Check(bad).verify(kind)
        except (AssertionError,IndexError):negative=True
        else:raise AssertionError('forward-reference negative control accepted')
        extra=copy.deepcopy(cert);extra['proof'][0]=['AX',12,0,0,0]
        try:Check(extra).verify(kind)
        except (AssertionError,IndexError):schema_negative=True
        else:raise AssertionError('thirteenth schema accepted')
        result.update(status='PASS_INDEPENDENT_EMITTED_SCHEMA_REPLAY',certificate=path.name,certificate_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),negative_forward_reference_rejected=negative,extra_axiom_rejected=schema_negative)
        out.append(result)
    report={'status':'PASS','schema_source':'pra_iter12_emitter.py plus its exact inherited formula definitions','schemas':12,'results':out,'scope':'Uniform AX/MP certificates checked independently. Goodstein artifact is explicitly a derived rule with three premises; recursion artifact has none. This does not finish first-order PRA or numerical machine calibration.'}
    (root/'pra12-calibration-check.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
if __name__=='__main__':main()
