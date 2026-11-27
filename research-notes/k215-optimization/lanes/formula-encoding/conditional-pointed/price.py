from pathlib import Path
import sys,json,time,hashlib
HERE=Path(__file__).resolve().parent
PA=HERE.parent/'pa196-backend'
sys.path.insert(0,str(PA))
import baseline as e
from compile_k import safe,close_safe
from pa_word_dp import optimize
I,R,Q,N=e.I,e.R,e.Q,e.Nn

def point(b,k,m,swap=False):
    return I(N(R(k,b)),m) if swap else I(N(m),R(k,b))
def proposed(a,b,c,swap=False):
    return Q(c,I(close_safe(a,b,c,c),N(point(b,c,c,swap))))
def mapped_binding(old,new,lo,hi,length):
    delta=length-(hi-lo)
    def mapped(i):return i+delta if hi<=i else i
    def target(i):
        if lo<=i<hi:
            assert i==lo,('external entry into changed core',i)
            return lo
        return mapped(i)
    count=0
    for i,(effect,dests) in enumerate(old):
        if lo<=i<hi:continue
        assert new[mapped(i)]==[effect,[target(j) for j in dests]],i
        count+=1
    return count

def main():
    start=time.monotonic();results=[]
    for filename in ['pa-round2-0-0-h5swap.json','pa-round2-1-0-h5swap.json']:
        path=PA/filename;raw=path.read_bytes();tree=e.s.tree(json.loads(raw));lo,hi=2746,4108
        old=e.s.graph_intervals(e.s.sites(tree));actual,_=e.parse(tree,lo,hi)
        assert len(actual)==1 and actual[0][0]==safe('a','b','c')
        for variant in ['direct','commuted']:
            f=proposed('a','b','c',variant=='commuted');tokens=e.postfix(f)
            canonical=e.sp.serial([e.mac[x] for x in tokens]);length=len(e.flat(canonical))
            first=tokens[0];tokens=('Z','L'+first)+tokens[1:] if first in ('a','b','c') else tokens
            t=optimize(tree,lo,hi,tokens,width=3);rows=e.s.sites(t);g=e.s.graph_intervals(rows)
            parsed,_=e.parse(t,lo,lo+length);assert len(parsed)==1 and parsed[0][0]==f
            unchanged=mapped_binding(old,g,lo,hi,length)
            # Complete AX forest agrees before the changed bundle core.
            old_heads,_=e.parse(tree,503,2258);new_heads,_=e.parse(t,503,2258);assert old_heads==new_heads
            assert g==e.s.graph_arithmetic(rows)[0]
            out=Path(filename).stem+'-pointed-'+variant+'.json';data=e.s.compact(rows);(HERE/out).write_bytes(data)
            result={'base':filename,'base_sha256':hashlib.sha256(raw).hexdigest(),'variant':variant,'file':out,'sha256':hashlib.sha256(data).hexdigest(),'metrics':e.s.metrics(t),'old_core_primitives':hi-lo,'new_core_primitives':length,'unchanged_instructions_bound':unchanged,'ast':f,'tokens':e.postfix(f)}
            results.append(result);print(json.dumps(result),flush=True)
    pins={}
    for p in [PA/'compile_k.py',PA/'baseline.py',PA/'pa_word_dp.py',HERE.parent.parent/'k-schema'/'KUpper222.lean',HERE.parent.parent/'k-schema'/'KSeedModel222.lean',HERE.parent.parent/'equality-seed'/'generalized-safe-seed.txt']:
        pins[str(p)]=hashlib.sha256(p.read_bytes()).hexdigest()
    (HERE/'result.json').write_text(json.dumps({'seconds':time.monotonic()-start,'pins':pins,'results':results,'scope':'Exact AST and CFG source experiment only. No physical allocation or no-G completeness claim.'},indent=2)+'\n')
if __name__=='__main__':main()
