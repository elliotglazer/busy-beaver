"""Independent exact endpoint replay of the schematic selector theorem."""
from pathlib import Path
import json,hashlib
from check_pra12_calibration import Check
class SelectorCheck(Check):
    def endpoints(self,kind=None):
        Z,S,L,R=(self.put(x)for x in('Z','S','L','R'));C,P,E,It=self.C,self.P,self.E,self.It
        F=self.put('parameter','F');I=P(L,R);B=P(Z,I);T=P(C(S,L),R)
        lr,rr=C(L,R),C(R,R);h=C(rr,R)
        sel=C(lr,It(P(Z,P(L,I)),P(C(S,L),P(h,rr))))
        q=P(L,P(C(F,lr),C(F,rr)));lhs,rhs=C(F,sel),C(sel,q)
        assert self.cert['definitions']=={'F':F,'selector':sel,'transport':q,'left':lhs,'right':rhs}and self.cert['premises']==[]
        return{'selector_base':E(C(sel,B),L),'selector_successor':E(C(sel,T),rr),'uniform_selector_transport':E(lhs,rhs)},[]
if __name__=='__main__':
    root=Path(__file__).parent;path=root/'pra12-selector-schema.json';cert=json.loads(path.read_text());out=SelectorCheck(cert).verify(None)
    bad=dict(cert);bad['proof']=list(cert['proof']);bad['proof'][0]=['PREM',0]
    try:SelectorCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('unproved selector premise accepted')
    bad=dict(cert);bad['definitions']=dict(cert['definitions']);bad['definitions']['right']=cert['definitions']['left']
    try:SelectorCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('wrong selector endpoint accepted')
    out.update(status='PASS_INDEPENDENT_UNIFORM_SELECTOR_SCHEMA',sha256=hashlib.sha256(path.read_bytes()).hexdigest(),unproved_premise_rejected=True,wrong_endpoint_rejected=True,scope='F is a metasyntactic placeholder for any closed term; every substitution gives a closed zero-premise proof. No new theory constant or axiom.')
    (root/'pra12-selector-schema-check.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
