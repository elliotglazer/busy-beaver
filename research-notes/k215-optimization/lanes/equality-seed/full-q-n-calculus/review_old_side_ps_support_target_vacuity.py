"""Independent native target-vacuity review; no semantic absence inference."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import ast,copy,hashlib,json,time
SELF=Path(__file__).resolve();START=time.monotonic();H=SELF.parent
seed=H/'review_old_side_ps_support_transport.py'
assert hashlib.sha256(seed.read_bytes()).hexdigest()=='22a212f5b9d3e1671300680faf7707e2078291f5df3c3f8b34ec5076eea9734e'
# Exact independent source path and capture-safe target only; no parent proof consumed.
exec(compile(seed.read_text(encoding='utf-8-sig').split('\nreader=M/')[0],str(seed),'exec'),globals())
CP='67aaa1bfdc4325d1eb1aa18d055dfc72c7d7e822d56c3e8dd932f5aaf11524e6'
c=load(M/'native-old-side-ps-support20-to21-target-vacuity-certificate.json',CP)
assert hashlib.sha256((M/'native-old-side-ps-support20-to21-target-vacuity-proof.txt').read_bytes()).hexdigest()=='eaf2fc3329d982dc4b370e543dafe57d23567a00d80406b26cb8eef5b9a6bc1d'
assert 20 not in labs(TARGET)and 21 in labs(BODY)and fv(TARGET)=={1,17,21,40}
reader=M/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
rb=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 rb.append(st)
ns={'__file__':str(reader)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(reader),'exec'),ns);replay=ns['ns']['replay']
NAME='oldSidePSSupport20To21TargetVacuity';EXPECTED=I(TARGET,Q(20,TARGET))
POS={'source_PS':1071,'selected_Q20':1069,'source_body':1068,'unchanged_source_P0':1065,'target_PS':7436}
CALLS={'implicationVacuityQuantifiedAntecedent':792,'quantifierVacuityQuantifiedInput':166,'primitiveMembershipVacuity':56,'falsityVacuity':1}
def check(z):
 assert z['format']=='native-old-side-ps-support20-to21-target-vacuity-v1'
 assert z['source_specialization_sha256']==SP and z['C1_witness_sha256']==WP and z['parent_certificate_sha256']==BP
 assert z['templates'][:97]==base['templates']and z['terms'][:len(base['terms'])]==base['terms']and len(z['templates'])==98
 assert z['roots']==[NAME]and z['source_positions']==POS
 r=z['templates'][-1];iz=import_terms(z)
 assert r['name']==NAME and r['parameters']==[]and r['guards']==[]and iz(r['output'])==EXPECTED
 assert len(r['proof'])==3502
 assert Counter(row['args'][0]for row in r['proof']if row['rule']=='CALL')==CALLS
 assert set(row['rule']for row in r['proof'])=={'CALL','GEN','MP'}
 for k,v in {'SourceBody':BODY,'TargetBody':TARGET,'UnchangedSourceP0':p02,'SourcePS':ps2,'TargetC1PS':ps1}.items():assert iz(z['definitions'][k])==v
 for a,b in r['disequalities']:
  aa,bb=z['terms'][a],z['terms'][b];assert aa[0]==bb[0]=='NUM'and aa[1]!=bb[1]
 for j,row in enumerate(r['proof']):
  if row['rule']=='GEN':assert type(row['args'][1])is int and 0<=row['args'][1]<j
 done,sz,dp,ct=replay(z);assert not ct.get('CODE_ALIAS_R00',0);return done,sz,dp,ct
result=check(c);neg=[]
def reject(label,edit):
 z=copy.deepcopy(c);edit(z)
 try:check(z)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append(label)
 else:raise AssertionError(('accepted corruption',label))
reject('wrong specialization pin',lambda z:z.__setitem__('source_specialization_sha256','0'*64))
reject('wrong source position',lambda z:z['source_positions'].__setitem__('source_body',1069))
reject('wrong capture-safe target',lambda z:z['definitions'].__setitem__('TargetBody',z['definitions']['SourceBody']))
reject('changed retained P0',lambda z:z['definitions'].__setitem__('UnchangedSourceP0',z['definitions']['TargetBody']))
reject('missing representative guard',lambda z:z['templates'][-1]['disequalities'].pop(12))
reject('invented absence rule',lambda z:z['templates'][-1]['proof'][0].__setitem__('rule','FREE_VARIABLE_ABSENT'))
reject('open hypothesis',lambda z:z['templates'][-1]['proof'][0].__setitem__('rule','HYP'))
reject('altered native prefix',lambda z:z['templates'][0].__setitem__('output',z['definitions']['TargetBody']))
mi=next(j for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP')
gi=next(j for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='GEN')
reject('self MP',lambda z:z['templates'][-1]['proof'][mi]['args'].__setitem__(0,mi))
reject('future GEN',lambda z:z['templates'][-1]['proof'][gi]['args'].__setitem__(1,gi))
reject('wrong native CALL',lambda z:z['templates'][-1]['proof'][0]['args'].__setitem__(0,'nativeSourceVacuityAssumption'))
def add(z,a):z['terms'].append(a);return len(z['terms'])-1
def native_bad(label,kind):
 z=copy.deepcopy(c);r=z['templates'][-1];a=z['definitions']['SourceBody'];b=z['definitions']['TargetBody'];nums={v[1]:j for j,v in enumerate(z['terms'])if v[0]=='NUM'}
 if kind=='binder':r['output']=add(z,['I',b,add(z,['Q',nums[21],b])])
 elif kind=='drop':r['output']=add(z,['Q',nums[20],b])
 elif kind=='source':r['output']=add(z,['I',a,add(z,['Q',nums[21],a])])
 else:r['output']=add(z,['I',add(z,['Q',nums[20],a]),add(z,['Q',nums[21],b])])
 try:replay(z)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append(label)
 else:raise AssertionError(('native strengthening accepted',kind))
for label,k in [('wrong quantified label','binder'),('unconditional quantified target','drop'),('source vacuity overclaim','source'),('support alpha overclaim','alpha')]:native_bad(label,k)
assert time.monotonic()-START<25
report={'status':'INDEPENDENT_FINITE_NATIVE_PASS','certificate_sha256':CP,'source_positions':POS,'target_free_labels':sorted(fv(TARGET)),'target_all_labels_exclude20':True,'exact_endpoint':'Cprime -> Q20 Cprime, Cprime=S(C1068,20,21)','native_templates':len(result[0]),'root_rows':3502,'literal_guards':len(c['templates'][-1]['disequalities']),'actual_vacuity_CALLs':CALLS,'negative_controls':neg,'seconds':time.monotonic()-START,'reader_sha256':hashlib.sha256(SELF.read_bytes()).hexdigest(),'scope':'Target vacuity only. Source-vacuity and quantified support alpha remain separate.'}
rp=H/'old-side-ps-support-target-vacuity-independent-check.json'
with rp.open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
rh=hashlib.sha256(rp.read_bytes()).hexdigest()
note=f'''Independent old-side support20-to21 target-vacuity review: PASS

Exact certificate {CP} proves Cprime -> Q20 Cprime, with Cprime the independently reconstructed capture-safe S(C1068,20,21). The source body was recovered through the actual specialized-C2 U and PS binders. Cprime has free labels1,17,21,40 and contains no label20 anywhere; the source P0 remains literal. Its identity with the conditional-transport target is checked as source data, not imported as a proof premise.

All98 native templates replay under the unchanged strict Q218 reader. The retained97-template prefix is literal. The new3502-row closed proof uses792 actual implication-vacuity CALLs,166 quantifier-vacuity CALLs,56 membership-vacuity CALLs and one falsity-vacuity CALL. Its remaining rows are earlier-row GEN and MP. Each of24 literal inequalities is true. No source-alpha or same-binder lemma is silently added, and semantic label absence is never accepted as a native rule.

{len(neg)} targeted negatives reject, including an invented absence rule, missing guard, source/target changes, open/future rows and four endpoint strengthenings sent directly to the native reader. Positive replay plus controls took {report['seconds']:.3f} seconds. No producer generator, expanded proof tree, numeric giant or kernel build was run.

Reader {SELF.name}, SHA256 {report['reader_sha256']}.
Receipt {rp.name}, SHA256 {rh}.

Scope is target vacuity only. The source body contains bound21, so C -> Q21 C still needs its separate same-binder proof. Quantified support-alpha, whole PS, U and X0 remain outside this result. No correction required.
'''
np=H/'old-side-ps-support-target-vacuity-independent-review.txt'
with np.open('x',encoding='utf-8')as f:f.write(note)
print(json.dumps({'status':report['status'],'seconds':report['seconds'],'negatives':len(neg),'review_sha256':hashlib.sha256(np.read_bytes()).hexdigest(),'receipt_sha256':rh,'reader_sha256':report['reader_sha256']},indent=2))
