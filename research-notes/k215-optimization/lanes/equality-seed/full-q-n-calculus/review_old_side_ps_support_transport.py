"""Independent exact-source/native review of the conditional support transport."""
from pathlib import Path
from functools import lru_cache
import ast,copy,hashlib,json,time
SELF=Path(__file__).resolve();START=time.monotonic();H=SELF.parent
seed=H/'review_old_side_ps_gamma4.py';assert hashlib.sha256(seed.read_bytes()).hexdigest()=='9b3407730ca8a9a6af85cce9d3f7a31e35307b39cc6fc723e678c02af1b3af57'
__file__=str(seed);exec(compile(seed.read_text().split('\nA=clauses(p02)[4]')[0],str(seed),'exec'),globals());__file__=str(SELF)
CP='6e379937e5cb085dea53ce8c0297bfbff3f940c9470f2fc360456469a459133b'
c=load(M/'native-old-side-ps-support20-to21-transport-certificate.json',CP)
assert hashlib.sha256((M/'native-old-side-ps-support20-to21-transport-proof.txt').read_bytes()).hexdigest()=='39d3481bd93f1bd6aa857e0df3c004b5bbfe36b0b2b123885eb3f9d5d2f8edad'
_,q20=allD(ps2,17);assert q20==si(1069)and t[q20][0]=='Q'and t[t[q20][1]]==('NUM',20)
BODY=t[q20][2];assert BODY==si(1068)
TARGET=sub(BODY,20,21);GUARD=node('E',num(21),num(20))
assert fv(BODY)=={1,17,20,40}and fv(TARGET)=={1,17,21,40}
assert 21 not in fv(BODY)and 20 not in labs(TARGET)and 20 not in labs(p02)
dr,b=parts(BODY);well,fixed=parts(b);subset,p0=parts(fixed)
assert p0==p02 and sub(p02,20,21)==p02 and 20 not in labs(fixed)
assert TARGET==I(sub(dr,20,21),I(sub(well,20,21),fixed))
assert 21 in labs(BODY), 'source-vacuity cannot use syntactic label absence'
reader=M/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
rb=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 rb.append(st)
ns={'__file__':str(reader)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(reader),'exec'),ns);replay=ns['ns']['replay']
NAME='oldSidePSSupport20To21ConditionalTransport'
POSITIONS={'source_PS':1071,'selected_Q20':1069,'source_body':1068,'unchanged_source_P0':1065,'target_PS':7436}
EXPECTED=I(GUARD,I(BODY,TARGET))
def check(z):
 assert z['format']=='native-old-side-ps-support20-to21-transport-v1'
 assert z['source_specialization_sha256']==SP and z['C1_witness_sha256']==WP and z['parent_certificate_sha256']==BP
 assert z['templates'][:97]==base['templates']and z['terms'][:len(base['terms'])]==base['terms']and len(z['templates'])==98
 assert z['roots']==[NAME]and z['source_positions']==POSITIONS
 iz=import_terms(z);r=z['templates'][-1]
 assert r['name']==NAME and r['parameters']==[]and r['guards']==[]and len(r['proof'])==52
 assert iz(r['output'])==EXPECTED
 for k,v in {'SourceBody':BODY,'TargetBody':TARGET,'UnchangedSourceP0':p02,'SourcePS':ps2,'TargetC1PS':ps1}.items():assert iz(z['definitions'][k])==v
 for a,b in r['disequalities']:
  aa,bb=z['terms'][a],z['terms'][b];assert aa[0]==bb[0]=='NUM'and aa[1]!=bb[1]
 # The unchanged larger tail contains P0; this is an actual closed identity CALL.
 identity=[row for row in r['proof']if row['rule']=='CALL'and row['args'][0]=='conditionalIdentity'and list(map(iz,row['args'][1]))==[GUARD,fixed]]
 assert len(identity)==1 and iz(identity[0]['formula'])==I(GUARD,I(fixed,fixed))
 done,sz,dp,count=replay(z);assert not count.get('CODE_ALIAS_R00',0);return done,sz,dp,count
result=check(c);neg=[]
def reject(label,edit):
 z=copy.deepcopy(c);edit(z)
 try:check(z)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append(label)
 else:raise AssertionError(('accepted mutation',label))
reject('wrong source pin',lambda z:z.__setitem__('source_specialization_sha256','0'*64))
reject('wrong selected binder',lambda z:z['source_positions'].__setitem__('selected_Q20',1071))
reject('wrong target source body',lambda z:z['definitions'].__setitem__('TargetBody',z['definitions']['SourceBody']))
reject('P0 replaced',lambda z:z['definitions'].__setitem__('UnchangedSourceP0',z['definitions']['SourceBody']))
reject('missing representative guard',lambda z:z['templates'][-1]['disequalities'].pop(4))
reject('open hypothesis',lambda z:z['templates'][-1]['proof'][0].__setitem__('rule','HYP'))
reject('unchecked SUBST',lambda z:z['templates'][-1]['proof'][0].__setitem__('rule','SUBST'))
reject('changed native prefix',lambda z:z['templates'][0].__setitem__('output',z['definitions']['TargetBody']))
mi=next(j for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP')
reject('self MP',lambda z:z['templates'][-1]['proof'][mi]['args'].__setitem__(0,mi))
gi=next(j for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='GEN')
reject('future GEN',lambda z:z['templates'][-1]['proof'][gi]['args'].__setitem__(1,gi))
reject('unconditional target',lambda z:z['templates'][-1].__setitem__('output',z['definitions']['TargetBody']))
# Direct native-reader endpoint mutations, not rejected only by source metadata.
def add(z,term):z['terms'].append(term);return len(z['terms'])-1
def native_bad(label,kind):
 z=copy.deepcopy(c);r=z['templates'][-1];sb=z['definitions']['SourceBody'];tb=z['definitions']['TargetBody'];a=add(z,['I',sb,tb])
 nums={r[1]:j for j,r in enumerate(z['terms'])if r[0]=='NUM'}
 if kind=='reverseE':g=add(z,['E',nums[20],nums[21]]);r['output']=add(z,['I',g,a])
 elif kind=='dropE':r['output']=a
 elif kind=='alpha':q=add(z,['Q',nums[20],sb]);qp=add(z,['Q',nums[21],tb]);r['output']=add(z,['I',q,qp])
 else:r['output']=add(z,['I',sb,add(z,['Q',nums[21],sb])])
 try:replay(z)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append(label)
 else:raise AssertionError(('native overclaim accepted',kind))
for label,k in [('reversed E orientation','reverseE'),('removed E premise','dropE'),('quantified alpha overclaim','alpha'),('source vacuity overclaim','vac')]:native_bad(label,k)
assert time.monotonic()-START<25
report={'status':'INDEPENDENT_FINITE_NATIVE_PASS','certificate_sha256':CP,'source_positions':POSITIONS,'source_free_labels':sorted(fv(BODY)),'target_free_labels':sorted(fv(TARGET)),'guard':'E(21,20)','P0_identity_consumed_as_part_of_unchanged_tail':True,'source_contains_bound21':True,'native_templates':len(result[0]),'root_rows':52,'literal_guards':len(c['templates'][-1]['disequalities']),'negative_controls':neg,'seconds':time.monotonic()-START,'reader_sha256':hashlib.sha256(SELF.read_bytes()).hexdigest(),'scope':'Only E(21,20) -> C -> S(C,20,21). Source/target vacuity and quantified support alpha are not proved here.'}
rp=H/'old-side-ps-support-transport-independent-check.json'
with rp.open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
rh=hashlib.sha256(rp.read_bytes()).hexdigest()
note=f'''Independent old-side support20-to21 conditional transport: PASS

Exact certificate {CP}.
I recovered the selected body C1068 through the actual specialized U input PS1071 and its Q17/Q20 binders, not from the exported definition alone. Independent capture-safe substitution gives Cprime with free labels1,17,21,40; C has free1,17,20,40. The entire Subset/P0 tail contains no label20 and is literally unchanged. An actual conditionalIdentity CALL consumes that larger tail, so no large P0 substitution or new rule is assumed.

The exact closed endpoint is E(21,20)->(C->Cprime). The direction of E is checked explicitly. The literal97-template base is preserved and all98 native templates,52 new rows and8 true numeric inequalities replay under the unchanged strict Q218 reader. Every GEN uses an earlier closed proof row. No R00 alias or SUBST rule occurs.

{len(neg)} targeted corruptions reject. Four endpoint-strengthening mutations were sent directly to the native reader: reversed E, dropped E, quantified alpha and source vacuity. Full source audit/replay and controls took {report['seconds']:.3f} seconds. No producer was executed and no proof tree was expanded.

Reader {SELF.name}, SHA256 {report['reader_sha256']}.
Receipt {rp.name}, SHA256 {rh}.

The source contains bound21 even though21 is absent from its free variables; source-vacuity therefore remains a separate paid proof. Target-vacuity, support-alpha, whole PS and U are outside this certificate. No kernel theorem is claimed. No correction required.
'''
np=H/'old-side-ps-support-transport-independent-review.txt'
with np.open('x',encoding='utf-8')as f:f.write(note)
print(json.dumps({'status':report['status'],'seconds':report['seconds'],'negatives':len(neg),'review_sha256':hashlib.sha256(np.read_bytes()).hexdigest(),'receipt_sha256':rh,'reader_sha256':report['reader_sha256']},indent=2))
