import importlib.util,sys,json,hashlib
from pathlib import Path
base=Path(__file__).parent
spec=importlib.util.spec_from_file_location('qverify',base/'ordinary-q-flat-verifier.py')
m=importlib.util.module_from_spec(spec);sys.modules[spec.name]=m;spec.loader.exec_module(m)
F,V,Z,Su,Add,Mul,Eq,I,Q=m.F,m.V,m.Z,m.Su,m.Add,m.Mul,m.Eq,m.I,m.Q
A=Eq(V(0),V(1)); B=Eq(Z,V(3)); C=I(A,F); P=I(F,F)
ui_t=Su(V(2)); ui_ts=m.term_tokens(ui_t)
positives=[
 ('K',[(0,I(A,I(B,A)))]),
 ('S',[(1,I(I(A,I(B,C)),I(I(A,B),I(A,C))))]),
 ('Peirce',[(2,I(I(I(A,B),A),A))]),
 ('EF',[(3,I(F,A))]),
 ('UI-simple',[(4,I(Q(0,A),Eq(ui_t,V(1))),[len(ui_ts)]+ui_ts)]),
 ('UI-under-binder',[(4,I(Q(0,Q(3,Eq(V(0),V(3)))),Q(3,Eq(ui_t,V(3)))),[len(ui_ts)]+ui_ts)]),
 ('UI-shadow',[(4,I(Q(0,Q(0,A)),Q(0,A)),[2,0,1])]),
 ('UI-vacuous',[(4,I(Q(4,Q(1,A)),Q(1,A)),[2,0,1])]),
 ('QK',[(5,I(Q(0,I(A,B)),I(Q(0,A),Q(0,B))))]),
 ('V',[(6,I(A,Q(2,A)))]),
 ('MP',[(3,P),(0,I(P,I(F,P))),(9,I(F,P),[1,0])]),
 ('GEN',[(3,P),(10,Q(7,P),[0,7])]),
]
positives += [(f'EQ-{i}',[(7,a,[i])]) for i,a in enumerate(m.EQ_AXIOMS)]
positives += [(f'Q-{i}',[(8,a,[i])]) for i,a in enumerate(m.Q_AXIOMS)]
negative_rows=[
 ('fake-K',[(0,A)]),('fake-EF',[(3,F)]),
 ('capture',[(4,I(Q(0,Q(1,A)),Q(1,Eq(V(1),V(1)))),[2,0,1])]),
 ('UI-wrong-target',[(4,I(Q(0,A),A),[len(ui_ts)]+ui_ts)]),
 ('UI-renamed-bound',[(4,I(Q(0,Q(3,Eq(V(0),V(3)))),Q(4,Eq(ui_t,V(4)))),[len(ui_ts)]+ui_ts)]),
 ('QK-wrong-binder',[(5,I(Q(0,I(A,B)),I(Q(1,A),Q(0,B))))]),
 ('V-free',[(6,I(A,Q(0,A)))]),('EQ-wrong-number',[(7,m.EQ_AXIOMS[0],[1])]),
 ('Q-wrong-number',[(8,m.Q_AXIOMS[0],[1])]),
 ('MP-self',[(3,P),(9,P,[1,0])]),('MP-reversed',[(3,P),(0,I(P,I(F,P))),(9,I(F,P),[0,1])]),
 ('GEN-wrong-label',[(3,P),(10,Q(7,P),[0,8])]),('GEN-future',[(10,Q(0,P),[0,0])]),
 ('extra-K-annotation',[(0,I(A,I(B,A)),[0])]),('unknown-rule',[(11,P)])]
accepted=[]; rejected=[]; maxwork=0
for name,rows in positives:
    fs=m.fields(rows); r=m.verify_fields(fs,False)
    maxwork=max(maxwork,r['work']); accepted.append(name)
    try: m.verify_fields(fs,True)
    except m.Invalid: pass
    else: raise AssertionError('unexpected refutation '+name)
for name,rows in negative_rows:
    try: m.verify_fields(m.fields(rows),False)
    except m.Invalid: rejected.append(name)
    else: raise AssertionError('negative accepted '+name)
basefs=m.fields(positives[0][1])
for name,fs in [('truncated',basefs[:-1]),('trailing',basefs+[0]),('negative',[-1]),
                ('empty',[]),('zero-rows',[0]),('huge-count',[9999]),
                ('noninteger',[True]),('fake-record',[1,9999])]:
    try: m.verify_fields(fs,False)
    except m.Invalid: rejected.append(name)
    else: raise AssertionError('malformed accepted '+name)
limits=[m.Limits(fields=1),m.Limits(field_bits=1),m.Limits(depth=0),m.Limits(work=1)]
for lim in limits:
    try: m.verify_fields(basefs,False,lim)
    except m.ResourceLimit: pass
    else: raise AssertionError('resource cap not distinguished')
# Both storage formats must feed exactly the same verifier.
spec2=importlib.util.spec_from_file_location('qcode',base/'q-proof-flat-recoding.py')
c=importlib.util.module_from_spec(spec2);spec2.loader.exec_module(c)
for _,rows in positives:
    fs=m.fields(rows)
    rg=m.verify_fields(c.decode_gamma(c.encode_gamma(fs)),False)
    rf=m.verify_fields(c.decode_fixed(c.encode_fixed(fs)),False)
    assert rg==rf
report={'status':'PASS_BOUNDED_SYNTAX_CHECK','source_sha256':hashlib.sha256((base/'ordinary-q-flat-verifier.py').read_bytes()).hexdigest(),
        'positive_prefixes':accepted,'negative_cases':rejected,'resource_limits_distinguished':4,
        'both_storage_formats_checked':len(positives),'accepted_refutations':0,
        'max_work_count':maxwork,'kernel_proof':False,'q_to_native_compiler':False}
p=base/'ordinary-q-flat-verifier-tests.json'
if p.exists(): raise FileExistsError(p)
p.write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
print(json.dumps({k:v for k,v in report.items() if k not in ('positive_prefixes','negative_cases')}))
print('positive prefixes',len(accepted),'negative cases',len(rejected))
