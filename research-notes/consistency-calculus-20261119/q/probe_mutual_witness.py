"""Complete source costs for mutual-E witness and mutual-point CADJ.

The logical repair has a conventional finite native adapter. Physical runtime
and the full-universe B trace equivalence remain separate unresolved gates.
"""
from pathlib import Path
import hashlib,json,sys,time,types
OUT=Path(__file__).resolve().parent
REF=Path('C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/q-machine/viable-alternative')
sys.path[:0]=[str(REF),str(REF.parent/'full-first-order'),str(REF.parents[1]/'formula-encoding')]
import as_baseline as b
sys.modules['encoding_experiment']=types.SimpleNamespace(s=b.s,sp=b.sp,mac=b.mac,flat=b.pa.flat)
import word_dp
word_dp.e.mac=b.mac
def mutual(x,y,reverse=False):
    return b.And(b.E(y,x),b.E(x,y)) if reverse else b.And(b.E(x,y),b.E(y,x))
old=b.pa.tree;oldrows=b.pa.rows;oldcfg=b.s.graph_intervals(oldrows)
results=[]
for wh,ph in ((False,False),(False,True),(True,False),(True,True)):
    name=f'mutual-witness-w{int(wh)}p{int(ph)}'
    h5=b.Ex('b',mutual('a','b',wh))
    z=b.E('a','b');u=b.R('a','b')
    X,Y=b.R(z,u),b.R('a',u)
    point=mutual(u,'b',ph)
    theory=b.Ex(z,b.Q(u,b.And(b.I(b.I(Y,point),X),b.I(X,b.I(Y,point)))))
    bundle=b.N(b.I(theory,b.I(b.eq_vac,b.N(b.mem_vac))))
    ht=list(b.pa.postfix(h5));bt=list(b.pa.postfix(bundle))
    he=b.balanced([b.mac[t] for t in ht]);be=b.balanced([b.mac[t] for t in bt])
    hd=b.sp.size(he)-(1908-1677);bd=b.sp.size(be)-(3658-2258)
    start=time.monotonic()
    rawtree=b.sp.apply_closed_splices(old,{(1677,1908):he,(2258,3658):be})
    tree=word_dp.optimize(rawtree,1677,1908+hd,ht,width=1,zero_bound=6)
    tree=word_dp.optimize(tree,2258+hd,3658+hd+bd,bt,width=1,zero_bound=6)
    canonical=b.sp.apply_closed_splices(old,{(1677,1908):b.sp.serial([b.mac[t]for t in ht]),(2258,3658):b.sp.serial([b.mac[t]for t in bt])})
    rows=b.s.sites(tree);cfg=b.s.graph_intervals(rows)
    assert b.pa.flat(tree)==b.pa.flat(canonical)
    assert cfg==b.s.graph_intervals(b.s.sites(canonical))==b.s.graph_arithmetic(rows)[0]
    assert b.pa.parse(tree,1677,1908+hd)[0][0][0]==h5
    assert b.pa.parse(tree,2258+hd,3658+hd+bd)[0][0][0]==bundle
    def mp(i):
        if i<1677:return i
        if i<1908:return 1677
        if i<2258:return i+hd
        if i<3658:return 2258+hd
        return i+hd+bd
    outside=0
    for i in range(len(oldrows)):
        if 1677<=i<1908 or 2258<=i<3658:continue
        j=mp(i)
        assert rows[j][1:]==oldrows[i][1:]
        assert cfg[j][0]==oldcfg[i][0] and cfg[j][1]==[mp(k)for k in oldcfg[i][1]]
        outside+=1
    raw=b.s.compact(rows);path=OUT/(name+'.sites.json');path.write_bytes(raw)
    result={'name':name,'status':'FULL_SOURCE_LOGICALLY_REPAIRED_COST_PROBE',
      'source':path.name,'source_sha256':hashlib.sha256(raw).hexdigest(),
      'metrics':b.s.metrics(tree),'h5_span':[1677,1908+hd],
      'bundle_span':[2258+hd,3658+hd+bd],
      'outside_source_instructions_and_CFG_checked':outside,'seconds':time.monotonic()-start,
      'h5':h5,'point':point,'bundle':bundle,
      'native_adapter':'conventional finite proof through mutual-E and neighborhood equality',
      'ordinary_Q_B_literal_halting_iff':False,'full_runtime_verification':False}
    results.append(result)
    print(json.dumps({k:v for k,v in result.items() if k not in ('h5','point','bundle')}),flush=True)
(OUT/'mutual-witness-source-price.json').write_text(json.dumps(results,indent=2)+'\n')
