"""Independent endpoint and AX/MP replay for the typed compiler example."""
from pathlib import Path
import json,hashlib,copy
from check_pra12_calibration import Check

class CompilerCheck(Check):
    def endpoints(self,kind=None):
        Z,S,L,R=(self.put(x)for x in('Z','S','L','R'));C,P,E,It=self.C,self.P,self.E,self.It
        I=P(L,R);B=P(Z,I);T=P(C(S,L),R);lr=C(L,R);rr=C(R,R)
        def aux(g,h):return C(lr,It(P(Z,P(g,I)),P(C(S,L),P(h,rr))))
        hcount=C(S,R);w=C(hcount,P(L,lr));count=C(aux(Z,w),P(I,Z))
        one=C(C(S,Z),Z);hadd=C(S,lr);add=aux(I,hadd)
        u,v,w=(self.put('parameter',x)for x in('u','v','w'));triple=P(u,P(v,w))
        term=C(count,L);sigma=P(one,R);changed=C(count,one)
        expected={'nullary_composition_definition':E(one,C(S,Z)),'nullary_parameter_recursion_base':E(C(count,Z),Z),'nullary_parameter_recursion_step':E(C(count,S),C(hcount,P(I,count))),'addition_base':E(C(add,B),I),'addition_step':E(C(add,T),C(hadd,P(L,P(add,R)))),'projection0':E(C(L,triple),u),'projection1':E(C(lr,triple),v),'projection2':E(C(rr,triple),w),'tuple3_eta':E(P(L,P(lr,rr)),I),'substitution_example':E(changed,C(term,sigma))}
        count_source=['rec',['zero',0],['comp',2,['succ'],[['proj',2,1]]]]
        one_source=['comp',0,['succ'],[['zero',0]]]
        add_source=['rec',['proj',1,0],['comp',3,['succ'],[['proj',3,1]]]]
        expected_defs={'count':count,'one':one,'add':add,'count_source':count_source,'one_source':one_source,'add_source':add_source,'term_source':['app',count_source,[['var',0]]],'sigma_source':[['app',one_source,[]],['var',1]],'compiled_term':term,'compiled_substitution':sigma,'compiled_substituted_term':changed}
        assert self.cert['definitions']==expected_defs and self.cert['premises']==[]
        return expected,[]

if __name__=='__main__':
    P=Path(__file__).parent;path=P/'pra12-compiler-example.json';cert=json.loads(path.read_text());checker=CompilerCheck(cert);out=checker.verify(None)
    bad=copy.deepcopy(cert);bad['conclusions']['addition_base']['formula']=bad['conclusions']['addition_step']['formula']
    try:CompilerCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('wrong endpoint accepted')
    out.update(status='PASS_INDEPENDENT_COMPILER_EXAMPLE',certificate_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),wrong_endpoint_rejected=True,scope='Checks exact named source functions, their compiled term definitions, all ten endpoints and every AX/MP line. Does not prove the entire compiler correct for arbitrary input syntax.')
    (P/'pra12-compiler-check.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))

