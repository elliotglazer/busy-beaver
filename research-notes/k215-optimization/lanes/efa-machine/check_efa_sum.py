"""Small proof and exact-source checks for the sum candidate."""
from pathlib import Path
import json
import efa_horn as base
import efa_sum as h
import price_efa_sum as emission

class Proof(base.Proof):
    def put(self,row):
        self.steps.append(row);value=h.check_steps(self.steps)
        assert value is not None,row
        self.values.append(value);return len(self.steps)-1
    def ax(self,i,a=0,b=0,c=0):
        i={17:15,18:16,19:17,20:18,21:19}.get(i,i)
        return self.put([0,i,a,b,c])


def numeric(t,env):
    if isinstance(t,str):return int(t) if t.isdigit() else env[t]
    tag,x,y=t;x=numeric(x,env);y=numeric(y,env)
    return {'C':h.C,'P':h.P,'BR':h.SUM,'I':h.Imp,'E':h.E}[tag](x,y)


def main():
    p=Proof();x=p.ax(1,h.S);y=p.ax(1,h.L);pc=p.pair_cong(x,y)
    assert p.eq(pc)==(h.P(h.C(h.S,h.I),h.C(h.L,h.I)),h.P(h.S,h.L))
    initial=p.refl(h.C(h.Z,h.B))
    forward=p.trans(p.ax(2,h.T),p.sym(p.ax(2,h.D(h.Z))))
    end=p.induct(initial,forward,p.sym(forward),h.Z,h.Z,h.Z)
    assert p.eq(end)==(h.Z,h.Z)
    code=h.seq([h.seq(row) for row in p.steps]);assert h.check_code(code)==h.E(h.Z,h.Z)
    bad=[row[:] for row in p.steps];bad[-1][2]=pc
    assert h.check_steps(bad) is None
    assert h.search(20000) is None
    count=0
    for a in range(3):
        for b in range(3):
            for c in range(3):
                for i,t in enumerate(emission.axes):
                    assert numeric(t,dict(a=a,b=b,c=c))==h.axiom(i,a,b,c)
                    count+=1
    out={'status':'PASS_SUM_CANDIDATE_PROOF_CHECKS','proof_steps':len(p.steps),
         'proof_bits':code.bit_length(),'negative_controls':1,
         'bounded_search_prefix':20000,'emitter_checker_agreement':count,
         'reverse_EFA_comparison':'OPEN','literal_binary_machine':False}
    Path(__file__).with_suffix('.test.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out))

if __name__=='__main__':main()
