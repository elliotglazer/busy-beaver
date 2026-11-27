"""Version the first outer-alignment metadata; preserve its exact proof."""
from pathlib import Path
import ast,copy,hashlib,json,time
HERE=Path(__file__).resolve().parent;W=HERE.parents[2];START=time.monotonic()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
old=HERE/'native-input-p-outer-first-certificate.json'
assert sha(old)=='49e1f6d9bd408a999c0577e6836d952cba103d65a0fc6db1c78ba709ed229a5a'
c=json.loads(old.read_bytes());q=copy.deepcopy(c)
q['retained_domain_probes']=[[26,32],[32,33]]
q['final_two_step_domain_probes']=[[26,32],[27,33]]
q['metadata_revision']={'prior_certificate_sha256':sha(old),'reason':'FirstOuterAlignedP retains inner support32; support27 belongs to BothOuterAlignedP. No native term, schema, root, proof or endpoint changed.'}
assert q['terms']==c['terms'] and q['templates']==c['templates'] and q['definitions']==c['definitions']
base=W/'lanes/integration/q-parameter-well-review/review_parameter_well.py'
assert sha(base)=='fa374c55eb4831e2abda73591a2b4258336acf48903fd86930ff27a7438d853b'
s=base.read_text();g={'__file__':str(base)};exec(compile(s.split('r=source_check(c);source_negatives=[]')[0],str(base),'exec'),g)
I,Q,sub,split,num=[g[k]for k in ['imp','quant','replace_free','pair','num']]
P=g['new_f'][3];v,b=split(P,'Q');assert v==num(31)
Pf=Q(26,sub(b,31,26));_,b=split(Pf,'Q');dr,InnerOld=split(b);v,b=split(InnerOld,'Q');assert v==num(32)
InnerNew=Q(27,sub(b,32,27));Pa=Q(26,I(dr,InnerNew))
want={'CanonicalInputP8084':P,'FirstOuterAlignedP':Pf,'BothOuterAlignedP':Pa,'SecondOuterBefore':InnerOld,'SecondOuterAfter':InnerNew}
for path,data in [(old,q),(HERE/'native-input-p-outer-second-certificate.json',json.loads((HERE/'native-input-p-outer-second-certificate.json').read_bytes()))]:
 cm=g['load_dag'](data);assert {k:cm[v]for k,v in data['definitions'].items()}==want
 roots={r['name']:cm[r['output']]for r in data['templates']if r['name']in data['roots']}
 if path==old:assert roots=={'canonicalInputPFirstOuterAlignment':I(P,Pf)}
 else:assert roots=={'canonicalInputPSecondOuterInnerAlignment':I(InnerOld,InnerNew),'canonicalInputPSecondOuterFullAlignment':I(Pf,Pa)}
checker=W/'lanes/logical-basis/bb195-metatheory/check-native-library-q218.py';assert sha(checker)=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
body=[]
for st in ast.parse(checker.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(checker)};exec(compile(ast.Module(body=body,type_ignores=[]),str(checker),'exec'),env)
done,sz,depth,ct=env['ns']['replay'](q);assert len(done)==98
bad=copy.deepcopy(q);bad['templates'][-1]['output']=next(i for i,t in enumerate(q['terms'])if t==['NUM',1])
try:env['ns']['replay'](bad)
except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative=['actual root falsity rejected']
else:raise AssertionError('false root accepted')
raw=(json.dumps(q,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(q['terms'])<50000
out=HERE/'native-input-p-outer-first-v2-certificate.json'
with out.open('xb')as f:f.write(raw)
prior=json.loads((HERE/'second-generation.json').read_text())['aggregate_bounded_seconds']
r={'status':'NATIVE_FIRST_METADATA_CORRECTED_AND_REPLAYED','generator_sha256':sha(Path(__file__)),'old_certificate_sha256':sha(old),'certificate_sha256':sha(out),'proof_unchanged':True,'all_three_source_interfaces_reconstructed_independently':True,'negative_controls':negative,'seconds':time.monotonic()-START,'aggregate_bounded_seconds':prior+time.monotonic()-START,'first_stage_domains':[[26,32],[32,33]],'both_stage_domains':[[26,32],[27,33]],'bytes':len(raw),'terms':len(q['terms'])}
assert r['aggregate_bounded_seconds']<25
with (HERE/'first-v2-generation.json').open('x',encoding='utf-8')as f:json.dump(r,f,indent=2);f.write('\n')
print(json.dumps(r,indent=2))
