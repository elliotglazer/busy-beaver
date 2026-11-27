from pathlib import Path
from functools import lru_cache
from collections import Counter
import ast,copy,hashlib,json
ROOT=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization');H=ROOT/'lanes/equality-seed/full-q-n-calculus';M=ROOT/'lanes/logical-basis/bb195-metatheory'
BPATH=ROOT/'review/q218-u-integration/native-empty-p-u-domain-certificate.json';CPATH=M/'native-empty-p-class-certificate.json'
BP='0c49267cd2c5deaf6035cbbe401f41c68029a63381106523a6d110e41f532694';CP='6c1561456c4bd64ab8d893c77307e42fe9e72256d8d0d0efe3124f3daed3fb2a'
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
exec(compile(ast.Module(body=[n for n in ast.parse(helper.read_text()).body if isinstance(n,ast.FunctionDef) and n.name=='required'],type_ignores=[]),str(helper),'exec'))
@lru_cache(None)
def mt(i):
 t=clib['terms'][i]
 return T(t[0],mt(t[1]),mt(t[2])) if t[0] in ('I','Q','R','E') else T(*t)
s=copy.deepcopy(next(s for s in clib['templates'] if s['name']=='emptyApplicationsAreClassFixed'))
s['parameters']=[mt(i) for i in s['parameters']];s['output']=mt(s['output'])
for k in ('guards','disequalities'):s[k]=[[mt(a),mt(b)] for a,b in s[k]]
for rr in s['proof']:
 rr['formula']=mt(rr['formula']);a=rr['args'];k=rr['rule']
 if k=='CALL':rr['args']=[a[0],[mt(i) for i in a[1]],a[2]]
 elif k=='MP':pass
 elif k=='GEN':rr['args']=[mt(a[0]),a[1]]
 elif k=='R8':rr['args']=[*[mt(i) for i in a[:4]],a[4]]
 else:rr['args']=[mt(i) for i in a]
assert s['parameters']==s['guards']==s['disequalities']==[]
assert all(rr['args'][0] in schemas for rr in s['proof'] if rr['rule']=='CALL')
schemas[s['name']]=s
NA=base['definitions']['NoApp_empty3'];P=base['definitions']['P_row3'];U=base['definitions']['U_row3'];CL=mt(clib['definitions']['Class_row3'])
assert mt(clib['definitions']['NoApp'])==NA and s['output']==I(NA,CL)
def split(i):
 z=terms[i];assert z[0]=='I' and z[2]==F
 z=terms[z[1]];n=terms[z[2]];assert z[0]==n[0]=='I' and n[2]==F
 return z[1],n[1]
def right(p):return dne(neg_imp_right(p))
def intro(a,b):
 h=hyp(I(nodes[a][2],N(nodes[b][2])))
 return abstract(h,mp(mp(h,a),b))
oldi=base['definitions']['PU_support_body'];oldr=base['definitions']['PU_row_body']
d14,t=split(oldi);well,t=split(t);pp,t=split(t);uu,nn=split(t);assert(pp,uu,nn)==(P,U,NA)
d3,e14=split(oldr);assert e14==EX(num(14),oldi)
newi=AND(d14,AND(well,AND(P,AND(U,AND(CL,NA)))))
newr=AND(d3,EX(num(14),newi))
h=hyp(oldi);tail=right(h);pu=right(tail);un=right(pu);na=right(un)
cl=mp(call('emptyApplicationsAreClassFixed'),na)
body=intro(neg_imp_left(h),intro(neg_imp_left(tail),intro(neg_imp_left(pu),intro(neg_imp_left(un),intro(cl,na)))))
imap=abstract(h,body);assert nodes[imap][2]==I(oldi,newi)
emap14=contra(lift(num(14),contra(imap)))
h=hyp(oldr);rmap=abstract(h,intro(neg_imp_left(h),mp(emap14,right(h))))
source=call('emptySupportedPURelationExistsFixed');assert nodes[source][2]==EX(num(3),oldr)
result=mp(contra(lift(num(3),contra(rmap))),source)
assert nodes[result][2]==EX(num(3),newr)
new=export('emptySupportedPUClassExistsFixed',(),result,diseq=[list(a) for a in sorted(required(result))])
assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in new['disequalities'])
cert=dict(base);cert.update(format='native-empty-p-u-class-v1',templates=base['templates']+[s,new],roots=[new['name']],parent_certificate_sha256=BP,class_supplier_sha256=CP,definitions={**base['definitions'],'Class_row3':CL,'PUClass_support_body':newi,'PUClass_row_body':newr})
assert cert['templates'][:len(original['templates'])]==original['templates'] and cert['terms'][:len(original['terms'])]==original['terms']
reader=H/'review_native_r00_erasure.py';prefix=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 prefix.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=prefix,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
done,sizes,depths,counts=replay(cert)
neg=[]
for mode in ('class_without_NoApp','wrong_class_call','wrong_support_GEN','wrong_row_GEN','wrong_endpoint','missing_guard'):
 bad=copy.deepcopy(cert);ns=bad['templates'][-1]
 if mode=='class_without_NoApp':bad['templates'][-2]['output']=CL
 elif mode=='wrong_class_call':next(r for r in ns['proof'] if r['rule']=='CALL' and r['args'][0]=='emptyApplicationsAreClassFixed')['args'][0]='emptyInitialRelationHasUFixed'
 elif mode in ('wrong_support_GEN','wrong_row_GEN'):
  a,b=(14,3) if mode=='wrong_support_GEN' else (3,14)
  next(r for r in ns['proof'] if r['rule']=='GEN' and r['args'][0]==num(a))['args'][0]=num(b)
 elif mode=='wrong_endpoint':ns['output']=EX(num(3),oldr)
 else:ns['disequalities']=ns['disequalities'][1:]
 try:replay(bad)
 except (AssertionError,KeyError,IndexError,ValueError):neg.append(mode)
 else:raise AssertionError(mode)
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<2*1048576
assert hashlib.sha256(raw).hexdigest()=='4b8087d97d080dfc85aeb8f3d6475bbcc41e8de803cc8601d0159b37fb30f433'
out=ROOT/'review/q218-u-integration/native-empty-p-u-class-certificate.json'
assert not out.exists();out.write_bytes(raw)
receipt={'status':'SAVED_NATIVE_REPLAY_PASS','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'new_rows':len(new['proof']),'terms':len(terms),'guards':len(new['disequalities']),'tree_nodes':sizes[new['name']],'tree_depth':depths[new['name']],'negative_controls':neg,'source_called':'emptySupportedPURelationExistsFixed','class_called':'emptyApplicationsAreClassFixed'}
(ROOT/'review/q218-u-integration/native-empty-p-u-class-check.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
