"""One full-CADJ source family with fixed binders and shifted free labels."""
import hashlib
import json
import time
import price_adjunction as old

b=old.b
I,R,Q,E,N,Ex,Or,Iff=old.I,old.R,old.Q,old.E,old.N,old.Ex,old.Or,old.Iff
import sys
column = len(sys.argv)>1 and sys.argv[1]=='column'
name = 'column' if column else 'row'
formula=Ex('1',Q('0',Iff(R('0','1') if column else R('1','0'),I(R('0','a2') if column else R('a2','0'),E('0','b2')))))
forms=[I(E('a','b'),E('b','a')),b.bundle(formula)]
mac=dict(b.mac)
mac['a2']=b.sp.serial([mac['a']]+[('CI',1)]*2)
mac['b2']=b.sp.serial([mac['b']]+[('CI',1)]*2)

def main():
    tok=[t for f in forms for t in b.pa.postfix(f)]
    emitter=b.balanced([mac[t]for t in tok])
    tree=b.sp.apply_closed_splices(b.pa.tree,{(2258,3658):emitter})
    raw_metrics=b.s.metrics(tree)
    old.word_dp.e.mac=mac
    started=time.monotonic()
    final=old.word_dp.optimize(tree,2258,2258+b.sp.size(emitter),tok,width=1,zero_bound=6)
    rows=b.s.sites(final);cfg=b.s.graph_intervals(rows)
    assert cfg==b.s.graph_arithmetic(rows)[0]
    canonical=b.sp.apply_closed_splices(b.pa.tree,{(2258,3658):b.sp.serial([mac[t]for t in tok])})
    assert b.pa.flat(final)==b.pa.flat(canonical)
    assert cfg==b.s.graph_intervals(b.s.sites(canonical))
    original=b.s.graph_intervals(b.pa.rows)
    delta=len(rows)-len(b.pa.rows)
    def mp(i):return i if i<2258 else i+delta if i>=3658 else 2258
    for i in list(range(2258))+list(range(3658,len(b.pa.rows))):
        j=mp(i)
        assert rows[j][1:]==b.pa.rows[i][1:]
        assert cfg[j][0]==original[i][0]and cfg[j][1]==[mp(k)for k in original[i][1]]
    raw=b.s.compact(rows)
    path=old.HERE/('fixed01-cadj-'+name+'.sites.json');path.write_bytes(raw)
    report={'status':'CONDITIONAL_FIXED01_FULL_CADJ_SOURCE_PRICE','source':str(path),
      'source_sha256':hashlib.sha256(raw).hexdigest(),'raw_metrics':raw_metrics,
      'metrics':b.s.metrics(final),'emitter_interval':[2258,len(rows)-154],
      'formulas':forms,'tokens':tok,'heads_above_saved_top':9,
      'free_label_map':{'a2':'H+2','b2':'D+2'},'witness_binder':1,'membership_binder':0,
      'complete_instance':'H=0,D=1 gives free labels2,3; GEN and alpha give ordinary universal CADJ',
      'outside_instructions_checked':2412,'seconds':time.monotonic()-started,
      'scope':'Same intended full first-order CADJ+IRR; binder0 capture-aware relational adapter under review. Exact source/CFG price only, no allocation.'}
    (old.HERE/('fixed01-cadj-'+name+'-price-report.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:report[k]for k in ('status','source_sha256','raw_metrics','metrics','emitter_interval','seconds')}))

if __name__=='__main__':main()
