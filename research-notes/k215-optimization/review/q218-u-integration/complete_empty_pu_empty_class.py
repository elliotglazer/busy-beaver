from pathlib import Path
from functools import lru_cache
from collections import Counter
import ast,copy,hashlib,json
ROOT=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization');H=ROOT/'lanes/equality-seed/full-q-n-calculus';M=ROOT/'lanes/logical-basis/bb195-metatheory'
BPATH=ROOT/'review/q218-u-integration/native-empty-p-u-class-certificate.json';CPATH=M/'native-empty-p-class-certificate.json'
BP='4b8087d97d080dfc85aeb8f3d6475bbcc41e8de803cc8601d0159b37fb30f433';CP='6c1561456c4bd64ab8d893c77307e42fe9e72256d8d0d0efe3124f3daed3fb2a'
assert hashlib.sha256(BPATH.read_bytes()).hexdigest()==BP and hashlib.sha256(CPATH.read_bytes()).hexdigest()==CP
base=json.loads(BPATH.read_text());clib=json.loads(CPATH.read_text());original=copy.deepcopy(base)
terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=M/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
exec(compile(ast.Module(body=[n for n in ast.parse(builder.read_text()).body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
def T(k,*a):
 z=(k,*a)
 if z not in ix:
  assert len(terms)<50000
  ix[z]=len(terms);terms.append(list(z))
 return ix[z]
F=T('NUM',1);ZERO=T('NUM',0);num=lambda n:T('NUM',n)
helper=M/'build-native-empty-row-supported-well.py';assert hashlib.sha256(helper.read_bytes()).hexdigest()=='560d6d90a97246fdb61ccc9e9ae36b279e13b78000fd3aac80a73c9f1b6e7925'
exec(compile(ast.Module(body=[n for n in ast.parse(helper.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in ('required','vac')],type_ignores=[]),str(helper),'exec'))
@lru_cache(None)
def mt(i):
 t=clib['terms'][i]
 return T(t[0],mt(t[1]),mt(t[2])) if t[0] in ('I','Q','R','E') else T(*t)
s=copy.deepcopy(next(s for s in clib['templates'] if s['name']=='emptyRowHasEmptyDiagonalClassFixed'))
s['parameters']=[mt(i) for i in s['parameters']];s['output']=mt(s['output'])
for k in ('guards','disequalities'):s[k]=[[mt(a),mt(b)] for a,b in s[k]]
for rr in s['proof']:
 rr['formula']=mt(rr['formula']);a=rr['args'];k=rr['rule']
 if k=='CALL':rr['args']=[a[0],[mt(i) for i in a[1]],a[2]]
 elif k=='MP':pass
 elif k=='GEN':rr['args']=[mt(a[0]),a[1]]
 elif k=='R8':rr['args']=[*[mt(i) for i in a[:4]],a[4]]
 else:rr['args']=[mt(i) for i in a]
assert all(rr['args'][0] in schemas for rr in s['proof'] if rr['rule']=='CALL');schemas[s['name']]=s
NA=base['definitions']['NoApp_empty3'];P=base['definitions']['P_row3'];U=base['definitions']['U_row3'];CL=base['definitions']['Class_row3'];Empty=mt(clib['definitions']['Empty_r']);EC=mt(clib['definitions']['EmptyClass_row3'])
assert s['output']==I(Empty,EC) and mt(clib['definitions']['NoApp'])==NA and mt(clib['definitions']['Class_row3'])==CL
Well=mt(clib['definitions']['WitnessWell'])
def D(x):return Q(num(2),I(R(num(1),num(2)),R(x,num(2))))
def intro(a,b):
 h=hyp(I(nodes[a][2],N(nodes[b][2])))
 return abstract(h,mp(mp(h,a),b))
def right(p):return dne(neg_imp_right(p))
S=AND(D(num(3)),Empty)
NewInner=AND(D(num(14)),AND(Well,AND(P,AND(U,AND(CL,AND(EC,NA))))))
NewRow=AND(D(num(3)),EX(num(14),NewInner))
hs=hyp(S);hd=hyp(D(num(14)));er=right(hs)
na=mp(call('emptyRowHasNoApplicationsFixed'),er);pr=mp(call('emptyInitialRelationHasPFixed'),na);ur=mp(call('emptyInitialRelationHasUFixed'),na);cl=mp(call('emptyApplicationsAreClassFixed'),na);ec=mp(call('emptyRowHasEmptyDiagonalClassFixed'),er);well=mp(call('emptyRowHasSupportedWellFixedSupport14'),er)
assembled=intro(hd,intro(well,intro(pr,intro(ur,intro(cl,intro(ec,na))))))
local=abstract(hs,abstract(hd,assembled));assert nodes[local][2]==I(S,I(D(num(14)),NewInner))
mapper=mp(mp(call('conditionalExistentialMapWithVacuity',num(14),S,D(num(14)),NewInner),gen(num(14),local)),vac(S,num(14)))
ss=call('asDomainNonempty',num(1),num(14),num(2));assert nodes[ss][2]==EX(num(14),D(num(14)))
hs=hyp(S);support_exists=mp(mp(mapper,hs),ss);rowmap=abstract(hs,intro(neg_imp_left(hs),support_exists))
assert nodes[rowmap][2]==I(S,NewRow)
source=call('asDomainEmptyAxiom',num(1),num(3),num(5),num(2));assert nodes[source][2]==EX(num(3),S)
result=mp(contra(lift(num(3),contra(rowmap))),source);assert nodes[result][2]==EX(num(3),NewRow)
new=export('emptySupportedPUEmptyClassExistsFixed',(),result,diseq=[list(a) for a in sorted(required(result))])
assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in new['disequalities'])
cert=dict(base);cert.update(format='native-empty-p-u-empty-class-v1',templates=base['templates']+[s,new],roots=[new['name']],parent_certificate_sha256=BP,diagonal_supplier_sha256=CP,definitions={**base['definitions'],'Empty_AS_row3':Empty,'EmptyClass_row3':EC,'PUEmptyClass_support_body':NewInner,'PUEmptyClass_row_body':NewRow})
assert cert['templates'][:len(original['templates'])]==original['templates'] and cert['terms'][:len(original['terms'])]==original['terms']
reader=H/'review_native_r00_erasure.py';prefix=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 prefix.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=prefix,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
done,sizes,depths,counts=replay(cert)
negative=[]
for mode in ('NoApp_as_Empty','wrong_diagonal_call','wrong_AS_empty_source','wrong_support_source','wrong_support_GEN','missing_guard','wrong_endpoint','open_HYP'):
 bad=copy.deepcopy(cert);ns=bad['templates'][-1]
 if mode=='NoApp_as_Empty':bad['templates'][-2]['output']=I(NA,EC)
 elif mode=='wrong_diagonal_call':next(r for r in ns['proof'] if r['rule']=='CALL' and r['args'][0]=='emptyRowHasEmptyDiagonalClassFixed')['args'][0]='emptyApplicationsAreClassFixed'
 elif mode in ('wrong_AS_empty_source','wrong_support_source'):
  name='asDomainEmptyAxiom' if mode=='wrong_AS_empty_source' else 'asDomainNonempty'
  rr=next(r for r in ns['proof'] if r['rule']=='CALL' and r['args'][0]==name);aa=list(rr['args'][1]);aa[1]=num(14) if mode=='wrong_AS_empty_source' else num(3);rr['args']=[rr['args'][0],aa,rr['args'][2]]
 elif mode=='wrong_support_GEN':next(r for r in ns['proof'] if r['rule']=='GEN' and r['args'][0]==num(14))['args'][0]=num(3)
 elif mode=='missing_guard':ns['disequalities']=ns['disequalities'][1:]
 elif mode=='wrong_endpoint':ns['output']=EX(num(3),base['definitions']['PUClass_row_body'])
 else:ns['proof'][0]['rule']='HYP'
 try:replay(bad)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<2*1048576
assert hashlib.sha256(raw).hexdigest()=='9c1e379f18933c1f1c4ae94d2047a4f5d1d39422645748c7b92f307a015f58b4'
out=ROOT/'review/q218-u-integration/native-empty-p-u-empty-class-certificate.json'
assert not out.exists();out.write_bytes(raw)
receipt={'status':'SAVED_NATIVE_REPLAY_PASS','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'new_rows':len(new['proof']),'terms':len(terms),'guards':len(new['disequalities']),'tree_nodes':sizes[new['name']],'tree_depth':depths[new['name']],'negative_controls':negative,'actual_sources':['asDomainEmptyAxiom(1,3,5,2)','asDomainNonempty(1,14,2)']}
(ROOT/'review/q218-u-integration/native-empty-p-u-empty-class-check.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
