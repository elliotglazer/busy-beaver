"""Exact source checks and bounded native corruption tests for C1 Gamma4."""
from pathlib import Path
from datetime import datetime,timezone
import json,hashlib,copy,time
H=Path(__file__).resolve().parent;START=time.monotonic()
q=H/'build_c1_common_p0_intake.py';assert hashlib.sha256(q.read_bytes()).hexdigest()=='5448668907b368b8d72669e38ee7ed18c103d92e2cc7f3a3f57a3ff516eb5c32';g={'__file__':str(q)};exec(compile(q.read_text().split('\nreport=')[0],str(q),'exec'),g)
raw=(H/'native-c1-common-p0-gamma4-certificate.json').read_bytes();PIN='2ca2c563141abccc4d402cf83e0c62520615e09d9a39d7782223f6ea4ee24774';assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==PIN;c0=json.loads(raw)
base=json.loads((H/'native-neighborhood-probe-change-certificate.json').read_text());BP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';assert hashlib.sha256((H/'native-neighborhood-probe-change-certificate.json').read_bytes()).hexdigest()==BP
q=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(q.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';env={'__file__':str(q)};exec(compile(q.read_text().split('SUBPIN=')[0],str(q),'exec'),env);replay=env['ns']['replay']
A,B=g['olds'][4],g['news'][4];expected=g['t']('I',A,B)
# Recover the actual output relation/support and equality-filter shapes.
T=g['T'];arrow=g['arrow'];both=g['both'];ex=g['ex'];ad=g['ad'];F=g['F']
def gamma4_fields(j,labels):
 r,s,x,y=labels;dr,j=both(ex(j,r));ds,j=both(ex(j,s));well,fil=both(j);dx,j=ad(fil,x);dy,mat=ad(j,y);fw,bw=both(mat);at,rhs=arrow(fw);assert arrow(bw)==(rhs,at);ar,nb=both(rhs)
 return dict(row=r,support=s,members=[x,y],domains=[dr,ds,dx,dy],Well=well,AppT=at,AppR=ar,Nb=nb)
oldfields=gamma4_fields(A,(27,28,6,7));newfields=gamma4_fields(B,(31,32,33,34))
def expected_nb(x,y,q):
 t=g['t'];num=lambda v:t('NUM',v);rr=lambda a,b:t('R',num(a),num(b));ii=lambda a,b:t('I',a,b);qq=lambda z,a:t('Q',num(z),a);nn=lambda a:ii(a,F);aa=lambda a,b:nn(ii(a,nn(b)));iff=lambda a,b:aa(ii(a,b),ii(b,a))
 return aa(qq(q,iff(rr(x,q),rr(y,q))),qq(q,iff(rr(q,x),rr(q,y))))
assert oldfields['Nb']==expected_nb(6,7,100) and newfields['Nb']==expected_nb(33,34,4096)

def check(c):
 assert time.monotonic()-START<25
 assert len(c['templates'])==98 and c['templates'][:97]==base['templates'] and c['terms'][:len(base['terms'])]==base['terms'] and c['parent_certificate_sha256']==BP
 assert c['aligned_whole_p_sha256']==g['PINS']['aligned_c1'] and c['source_witness_sha256']==g['PINS']['c1_witness'] and c['full_x0_sha256']==g['PINS']['source']
 assert c['source_p0_fields']==[9149,7073] and c['source_gamma_index']==4
 ci=g['importer'](c);assert {k:ci(j)for k,j in c['definitions'].items()}=={'ActualAlignedOldGamma4_8893':A,'CanonicalC1Gamma4_6498':B}
 sc=c['templates'][-1];assert c['roots']==[sc['name']]==['c1AlignedP0Gamma4ToCanonicalGamma4'] and not(sc['parameters']or sc['guards']) and ci(sc['output'])==expected
 assert len(sc['disequalities'])==177 and len(set(tuple(sorted(x))for x in sc['disequalities']))==177
 for x,y in sc['disequalities']:
  a,b=c['terms'][x],c['terms'][y];assert a[0]==b[0]=='NUM'and type(a[1])is type(b[1])is int and a[1]!=b[1]
 assert not any(r['rule']in('HYP','SUBST','ALPHA','CODE_ALIAS_R00','GATE')for r in sc['proof'])
 done,sz,dp,ct=replay(c);return {'templates':len(done),'rows':len(sc['proof']),'guards':len(sc['disequalities']),'tree_nodes_symbolic_only':sz[sc['name']],'numeric_depth':dp[sc['name']]}
result=check(c0);negative=[]
def bad(name,edit,native=False):
 c=copy.deepcopy(c0);edit(c)
 try:(replay if native else check)(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('accepted',name))
bad('wrong P0 source',lambda c:c['source_p0_fields'].__setitem__(0,7385))
bad('wrong Gamma index',lambda c:c.__setitem__('source_gamma_index',5))
bad('wrong canonical definition',lambda c:c['definitions'].__setitem__('CanonicalC1Gamma4_6498',c['definitions']['ActualAlignedOldGamma4_8893']))
bad('missing input implication',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['CanonicalC1Gamma4_6498']))
bad('parent pin',lambda c:c.__setitem__('parent_certificate_sha256','0'*64))
for rule in('HYP','SUBST','ALPHA'):bad('new rule '+rule,lambda c,rule=rule:c['templates'][-1]['proof'][0].__setitem__('rule',rule),True)
def mp(c):
 sc=c['templates'][-1];j,r=next((j,r)for j,r in enumerate(sc['proof'])if r['rule']=='MP');r['args'][0]=j
bad('MP self reference',mp,True)
def gen(c):
 sc=c['templates'][-1];next(r for r in sc['proof']if r['rule']=='GEN')['args'][1]=len(sc['proof'])
bad('GEN future reference',gen,True)
def probe(c):
 r=next(r for r in c['templates'][-1]['proof']if r['rule']=='CALL'and r['args'][0]=='neighborhoodProbe100To4096');r['args'][0]='neighborhoodProbe4096To100'
bad('wrong probe direction',probe,True)
for ix in(0,44,88,132,176):bad('missing guard '+str(ix),lambda c,ix=ix:c['templates'][-1]['disequalities'].pop(ix),True)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C1_GAMMA4_EXACT_SOURCE_NATIVE_TEST_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':PIN,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'result':result,'source':[8893,6498],'source_p0':[9149,7073],'old_output_roles':[27,28,6,7],'new_output_roles':[31,32,33,34],'free_labels':[1,29],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'One exact Gamma4 child. No C2 relabeling inference, whole P0, P, U or C1 proof.'}
out=H/'native-c1-common-p0-gamma4-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
