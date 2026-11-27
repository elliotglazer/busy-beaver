"""Complete EFA-candidate AX/MP register source based on the C0 driver.
This is NOT yet a binary TM and the compact theory comparison remains open.
"""
from pathlib import Path
from hashlib import sha256
import json,sys
import price_efa_horn as q
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'q-machine'))
import c0_driver as d
s,sp=q.s,q.sp
inc=('CI',1)



mac={name:d.mac[name] for name in ('a','b','c')}
mac['I']=d.mac['I'];mac['E']=(mac['I'],inc)
mac['C']=q.enc.mac['I'] # independently tested K215 four-times-Cantor helper
mac['BR']=(mac['C'],(inc,inc));mac['P']=(mac['C'],(inc,(inc,inc)))
mac['0']=d.mac['Z']
for n in (1,5,9,13,17,21,25):
    one=(d.mac['Z'],inc)
    mac[str(n)]=one if n==1 else (one,q.balance([q.four]*((n-1)//4)))


def build(emitter):
    wrapper=sp.serial([d.mac['readB'],d.mac['readA'],emitter])
    goal=q.balance([('CI',6)]*25) # original goal5 becomes5-1+25=29
    assert s.boundary(wrapper)==(0,0,False)
    return sp.apply_closed_splices(d.base,{(41,3037):wrapper,(3044,3045):goal})


def main():
    groups=[[mac[t] for t in q.tokens(ax)] for ax in q.axes]
    variants=[]
    shapes={'balanced_flat':q.balance(sum(groups,[])),
            'balanced_axioms':q.balance([q.balance(g) for g in groups]),
            'serial_flat':sp.serial(sum(groups,[])),
            'serial_axioms':sp.serial([sp.serial(g) for g in groups])}
    trees={}
    for name,emitter in shapes.items():
        tree=build(emitter);trees[name]=tree
        variants.append({'shape':name,'source_metrics':s.metrics(tree),
                         'emitter_metrics':s.metrics(emitter)})
    admissible=[x for x in variants if x['source_metrics']['maximum_zero_run']<=6]
    chosen=min(admissible or variants,key=lambda x:x['source_metrics']['dag_nodes'])
    tree=trees[chosen['shape']]
    rows=s.sites(tree);cfg,checks=s.graph_arithmetic(rows)
    assert cfg==s.graph_intervals(rows)
    raw=(json.dumps(rows,separators=(',',':'))+'\n').encode('ascii')
    cg=(json.dumps(cfg,separators=(',',':'))+'\n').encode('ascii')
    word=d.flat(d.base);actual=d.flat(tree)
    wrapper=sp.serial([d.mac['readB'],d.mac['readA'],shapes[chosen['shape']]])
    assert actual[:41]==word[:41]
    assert actual[41+len(d.flat(wrapper)):41+len(d.flat(wrapper))+7]==word[3037:3044]
    assert actual[-(len(word)-3045):]==word[3045:]
    out={'status':'COMPLETE_CANDIDATE_REGISTER_SOURCE_NOT_BINARY_TM',
         'theory':'EFA algebra candidate, reverse interpretation open',
         'templates':22,'proof_rules':['AX','MP'],'goal_code':29,
         'read_order':['readB','readA'],'variants':variants,'chosen':chosen,
         'zero_run_limit_6_met':bool(admissible),
         'source_sha256':sha256(raw).hexdigest(),'cfg_sha256':sha256(cg).hexdigest(),
         'independent_control_flow_checks':checks,'source_boundary':s.boundary(tree),
         'changed_intervals':[[41,3037],[3044,3045]],
         'preserved_intervals':[[0,41],[3037,3044],[3045,len(word)]],
         'remaining':['EFA reverse algebra comparison','driver binding for22rows and target29',
                      'literal binary table generation','unbounded simulation and blank admission']}
    here=Path(__file__).parent
    (here/'efa-machine.sites.json').write_bytes(raw)
    (here/'efa-machine-cfg.json').write_bytes(cg)
    (here/'efa-machine-build.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out))

if __name__=='__main__':main()


