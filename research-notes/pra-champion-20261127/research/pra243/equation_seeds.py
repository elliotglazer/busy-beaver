"""Build a small closed set of equational certificates needed for the new H11 comparison."""
from pathlib import Path
import sys,json,hashlib,collections
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
old=here.parents[2]/'busy-beaver-release'/'research-notes'/'k215-optimization'/'lanes'/'pra-machine'
sys.path.insert(0,str(old))
from pra12_compiler import Var,App,Succ
from pra12_boolean import NZ,SUB,MUL,EQ,Z,O
from pra12_equality_axioms import equality_prerequisites
from pra12_equality_guard import equality_guard
from pra12_boolean_substitution import zero_bridges
from pra12_witness_defect import slice_source
import pra12_equations as eq

def main():
    x,y=Var(0),Var(1);S=lambda t:App(Succ,t);E=lambda a,b:App(EQ,a,b)
    p0,f0=equality_prerequisites()
    p1,f1,_=equality_guard(x,1)
    p2,f2=zero_bridges()
    # Each expected endpoint below is independent of producer's 'facts' bookkeeping.
    seeds=[
      ('diagonal',p0,f0['equality_reflexive'],(1,E(x,x),O)),
      ('successor-subtraction',p0,f0['subtraction_successor_pair'],(2,App(SUB,S(x),S(y)),App(SUB,x,y))),
      ('right-zero',p2,f2['equality_zero_right'],(1,E(x,Z),App(NZ,x))),
      ('equality-mask',p1,f1['literal_equality_guard'],
       (2,App(MUL,E(x,y),x),App(MUL,E(x,y),y)))]
    nodes=[];ix={}
    def code(n):
        if n in ix:return ix[n]
        if isinstance(n,tuple):encoded=['T',*[code(v) for v in n]]
        elif isinstance(n,str):encoded=['S',n]
        else:assert type(n) is int;encoded=['N',n]
        j=len(nodes);nodes.append(encoded);ix[n]=j;return j
    data={}
    for name,proof,ref,target in seeds:
        rows,mapping=slice_source(proof.rows,[ref]);end=mapping[ref]
        values=eq.check(rows)
        assert values[end]==target
        data[name]={'rows':[code(r)for r in rows],'end':end,'endpoint':code(target)}
    obj={'nodes':nodes,'seeds':data}
    raw=(json.dumps(obj,separators=(',',':'))+'\n').encode()
    (here/'equation-seeds.json').write_bytes(raw)
    result={'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'nodes':len(nodes),
            'seed_rows':{k:len(v['rows']) for k,v in data.items()}}
    print(json.dumps(result))
    (here/'equation-seeds-build.json').write_bytes((json.dumps(result,indent=2)+'\n').encode())
if __name__=='__main__':main()
