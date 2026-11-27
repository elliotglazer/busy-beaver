"""One original-PA196 bundle-factor swap, with an exact identity control."""
from pathlib import Path
import collections
import hashlib
import itertools
import json
import sys
import time

HERE=Path(__file__).resolve().parent
LANES=HERE.parents[1]
sys.path.insert(0,str(LANES/'formula-encoding/pa196-backend'))
import baseline as e
from pa_word_dp import optimize

lo,hi=2258,2746
base=e.tree
base_rows=e.s.sites(base)
base_cfg=e.s.graph_intervals(base_rows)
base_word=e.flat(base)
delta=e.I(e.E('a','b'),e.Q('c',e.E('a','b')))
vac=e.I(e.R('a','b'),e.Q('c',e.R('a','b')))
old_bundle=e.Nn(e.I(delta,e.I(vac,e.qgate('a','b','c'))))
new_bundle=e.Nn(e.I(vac,e.I(delta,e.qgate('a','b','c'))))
parsed,_=e.parse(base,2258,3658)
assert len(parsed)==1 and parsed[0][0]==old_bundle
assert e.s.metrics(base)['dag_nodes']==182

slots=[]
def gather(t,path='',start=0):
    end=start+e.sp.size(t)
    if end<=lo or start>=hi:return
    if lo<=start and end<=hi:
        assert e.s.boundary(t)==(0,0,False)
        slots.append((start,end,path,t))
        return
    if not e.s.leaf(t):
        gather(t[0],path+'0',start)
        gather(t[1],path+'1',start+e.sp.size(t[0]))
gather(base)

patterns=collections.defaultdict(list)
for t in e.sp.nodes(base):
    if e.s.boundary(t)==(0,0,False):
        w=e.flat(t)
        patterns[w[0]].append((w,t))
for k in patterns:patterns[k].sort(key=lambda x:-len(x[0]))

def cover(word):
    best={len(word):(0,[])}
    for i in range(len(word)-1,-1,-1):
        candidates=[]
        for w,t in patterns[word[i]]:
            j=i+len(w)
            if j in best and word[i:j]==w:
                candidates.append((1+best[j][0],-len(w),[t]+best[j][1]))
        if candidates:
            n,_,trees=min(candidates,key=lambda x:x[:2]);best[i]=(n,trees)
    return best[0][1]if 0 in best else None

def main():
    imp=lambda p,q:not p or q
    for a,b,c,f in itertools.product((False,True),repeat=4):
        assert imp(imp(a,imp(b,c)),f)==imp(imp(b,imp(a,c)),f)
    macros=dict(e.mac)
    results=[]
    for name,forms,wanted in [('identity',[delta,vac],old_bundle),('swap',[vac,delta],new_bundle)]:
        assert not results or results[0]['exact_identity']
        tok=sum((e.postfix(f)for f in forms),())
        word=sum((e.flat(macros[t])for t in tok),())
        assert len(word)==hi-lo
        expected=base_word[:lo]+word+base_word[hi:]
        tree=base
        details=[]
        failed=False
        start=time.monotonic()
        for a,b,path,old in slots:
            chunks=cover(expected[a:b])
            if chunks is None:
                details.append({'span':[a,b],'path':path,'status':'NO_CLOSED_COVER'})
                failed=True;break
            e.mac={str(i):t for i,t in enumerate(chunks)}
            try:
                tree=optimize(tree,a,b,tuple(e.mac),width=1,zero_bound=6)
            except Exception as ex:
                details.append({'span':[a,b],'path':path,'status':'DP_ERROR','error':str(ex)})
                failed=True;break
            details.append({'span':[a,b],'path':path,'closed_chunks':len(chunks)})
        e.mac=macros
        result={'variant':name,'failed':failed,'slots':details,'seconds':time.monotonic()-start}
        if not failed:
            actual=e.s.sites(tree)
            cfg=e.s.graph_intervals(actual)
            assert e.flat(tree)==expected and cfg==e.s.graph_arithmetic(actual)[0]
            canonical=e.sp.apply_closed_splices(base,{(lo,hi):e.sp.serial([macros[t]for t in tok])})
            assert cfg==e.s.graph_intervals(e.s.sites(canonical))
            ast,_=e.parse(tree,2258,3658)
            assert len(ast)==1 and ast[0][0]==wanted
            outside=list(range(lo))+list(range(hi,len(actual)))
            assert all(actual[i]==base_rows[i]and cfg[i]==base_cfg[i]for i in outside)
            raw=e.s.compact(actual)
            result.update(metrics=e.s.metrics(tree),exact_identity=tree==base,
              source_sha256=hashlib.sha256(raw).hexdigest(),
              outside_instructions_checked=len(outside),AST_verified=True,
              full_CFG_verified=True,truth_table_cases=16,
              bad_CI1_sites=[i for i,(p,o,a)in enumerate(actual)if o=='CI'and a==1 and p.endswith('000000')])
            (HERE/(name+'.sites.json')).write_bytes(raw)
        results.append(result)
        print(json.dumps(result),flush=True)
    (HERE/'result.json').write_text(json.dumps({'original_source_sha256':hashlib.sha256(e.s.compact(base_rows)).hexdigest(),
      'changed_interval':[lo,hi],'results':results,
      'scope':'One original-PA196 EqVac/MemVac swap; qGate, guards, GEN, rho8, other heads unchanged. No physical allocation.'},indent=2)+'\n')

if __name__=='__main__':main()
