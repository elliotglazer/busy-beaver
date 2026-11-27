from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,json,hashlib
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization');H=ROOT/'lanes/equality-seed/full-q-n-calculus';M=ROOT/'lanes/logical-basis/bb195-metatheory';D=ROOT/'review/q218-u-integration'
BP='9c1e379f18933c1f1c4ae94d2047a4f5d1d39422645748c7b92f307a015f58b4'
CP='2650e9651c0bcc8dd9c0d7b21da73f990879cd5bdb505ddfd5546e6d086d0ad5'
FP='ae6510449e239887c2f73a86e60234afdbc3ae6c6fbcab88173b5ad21ab559d7'
def load(p,h):
 assert hashlib.sha256(p.read_bytes()).hexdigest()==h
 return json.loads(p.read_text())
base=load(D/'native-empty-p-u-empty-class-certificate.json',BP);original=copy.deepcopy(base)
comp=load(D/'native-empty-graph-composition-certificate.json',CP);fun=load(M/'native-empty-source-function-certificate.json',FP)
terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=M/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
exec(compile(ast.Module(body=[s for s in ast.parse(builder.read_text()).body if isinstance(s,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
def T(k,*a):
 z=(k,*a)
 if z not in ix:
  assert len(terms)<50000
  ix[z]=len(terms);terms.append(list(z))
 return ix[z]
F=T('NUM',1);ZERO=T('NUM',0);num=lambda n:T('NUM',n)
helper=H/'build-native-empty-union-p-witness.py';assert hashlib.sha256(helper.read_bytes()).hexdigest()=='b7ef269c6ac933fa9c209ac7d17df8a08501cd1cbc532725bf07b97d6d24c94b'
want={'iff','Dom','allD','exD','Nb','Sing','Dbl','Pair','App','fv','labels','subst','apps','transport','vac','required','intro','right','lift_allD'}
exec(compile(ast.Module(body=[s for s in ast.parse(helper.read_text()).body if isinstance(s,ast.FunctionDef) and s.name in want],type_ignores=[]),str(helper),'exec'))
added=[]
def import_schemas(source,names,rename=None,newnames=None):
 rename=rename or {};newnames=newnames or {}
 @lru_cache(None)
 def mt(i):
  t=source['terms'][i]
  if t[0]=='NUM':return num(rename.get(t[1],t[1]))
  return T(t[0],mt(t[1]),mt(t[2])) if t[0] in ('I','Q','R','E') else T(*t)
 for name in names:
  s=copy.deepcopy(next(s for s in source['templates'] if s['name']==name));s['name']=newnames.get(name,name)
  s['parameters']=[mt(i) for i in s['parameters']];s['output']=mt(s['output'])
  for k in ('guards','disequalities'):s[k]=[[mt(a),mt(b)] for a,b in s[k]]
  for rr in s['proof']:
   rr['formula']=mt(rr['formula']);a=rr['args'];k=rr['rule']
   if k=='CALL':rr['args']=[newnames.get(a[0],a[0]),[mt(i) for i in a[1]],a[2]]
   elif k in ('MP','CODE_ALIAS_R00'):pass
   elif k=='GEN':rr['args']=[mt(a[0]),a[1]]
   elif k=='R8':rr['args']=[*[mt(i) for i in a[:4]],a[4]]
   else:rr['args']=[mt(i) for i in a]
  assert s['name'] not in schemas
  assert all(r['args'][0] in schemas for r in s['proof'] if r['rule']=='CALL')
  schemas[s['name']]=s;added.append(s)
 return mt
mc=import_schemas(comp,comp['roots'])
fnames=fun['roots'];frenames={n:n.replace('Fixed','F31Y34Fixed') for n in fnames}
mf=import_schemas(fun,fnames,{3:31,12:34},frenames)
u,v,j,f,g,h,X,Y,Z=map(num,(6,7,13,31,32,3,11,34,12))
NF=allD(u,allD(v,N(App(f,u,v))));NH=base['definitions']['NoApp_empty3'];ECX=allD(u,N(App(X,u,u)))
assert NH==allD(u,allD(v,N(App(h,u,v))))
assert NF==mf(fun['definitions']['NoApp'])
assert ECX==mf(fun['definitions']['EmptyClass_X'])
FUNF=mf(fun['definitions']['Fun_fXY']);COMP=mc(comp['definitions']['Compose_g32_f31_h3'])
RangeH=allD(u,allD(v,I(App(h,u,v),AND(App(X,u,u),App(Z,v,v)))))
UniqueH=allD(j,I(App(h,u,j),Nb(j,v)))
TotalH=allD(u,I(App(X,u,u),exD(v,AND(App(h,u,v),UniqueH))))
FUNH=AND(RangeH,TotalH)
RangeF=allD(u,allD(v,I(App(f,u,v),AND(App(X,u,u),App(Y,v,v)))))
UniqueF=allD(j,I(App(f,u,j),Nb(j,v)))
TotalF=allD(u,I(App(X,u,u),exD(v,AND(App(f,u,v),UniqueF))))
assert FUNF==AND(RangeF,TotalF)
def neg_explosion(A,B):
 hn=hyp(N(A));ha=hyp(A)
 return abstract(hn,abstract(ha,explode(mp(hn,ha),B)))
rng=lift_allD(u,lift_allD(v,neg_explosion(App(h,u,v),AND(App(X,u,u),App(Z,v,v)))))
tot=lift_allD(u,neg_explosion(App(X,u,u),exD(v,AND(App(h,u,v),UniqueH))))
hn=hyp(NH);he=hyp(ECX);local=abstract(hn,abstract(he,intro(mp(rng,hn),mp(tot,he))))
assert nodes[local][2]==I(NH,I(ECX,FUNH))
ss=export('emptyGraphIsFunctionFromEmptyClassFixed',(),local,diseq=[list(a) for a in sorted(required(local))]);added.append(ss)
def split(i):
 z=terms[i];assert z[0]=='I' and z[2]==F
 z=terms[z[1]];n=terms[z[2]];assert z[0]==n[0]=='I' and n[2]==F
 return z[1],n[1]
oldi=base['definitions']['PUEmptyClass_support_body'];oldr=base['definitions']['PUEmptyClass_row_body']
fields=[];tail=oldi
for _ in range(6):
 a,tail=split(tail);fields.append(a)
fields.append(tail)
assert fields[-1]==NH
d3,e14=split(oldr);assert e14==EX(num(14),oldi)
HYP=AND(ECX,FUNF)
newi=AND(oldi,AND(FUNH,COMP));newr=AND(d3,EX(num(14),newi))
hh=hyp(HYP);oi=hyp(oldi);hn=oi
for _ in range(6):hn=right(hn)
assert nodes[hn][2]==NH
nff=apps(call(frenames['emptyClassForcesFunctionGraphEmptyFixed']),neg_imp_left(hh),right(hh))
fnh=apps(call('emptyGraphIsFunctionFromEmptyClassFixed'),hn,neg_imp_left(hh))
cp=apps(call('emptyGraphsGiveCompositionFixed'),nff,hn)
locali=abstract(hh,abstract(oi,intro(oi,intro(fnh,cp))))
assert nodes[locali][2]==I(HYP,I(oldi,newi))
emap14=apps(call('conditionalExistentialMapWithVacuity',num(14),HYP,oldi,newi),gen(num(14),locali),vac(HYP,14))
hh=hyp(HYP);hr=hyp(oldr)
rmap=abstract(hh,abstract(hr,intro(neg_imp_left(hr),apps(emap14,hh,right(hr)))))
assert nodes[rmap][2]==I(HYP,I(oldr,newr))
emap3=apps(call('conditionalExistentialMapWithVacuity',num(3),HYP,oldr,newr),gen(num(3),rmap),vac(HYP,3))
source=call('emptySupportedPUEmptyClassExistsFixed');assert nodes[source][2]==EX(num(3),oldr)
hh=hyp(HYP);proof=abstract(hh,apps(emap3,hh,source))
assert nodes[proof][2]==I(HYP,EX(num(3),newr))
new=export('emptySourceHasTypedUCompositionWitnessFixed',(),proof,diseq=[list(a) for a in sorted(required(proof))]);added.append(new)
assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for s in added for a,b in s['disequalities'])
cert=dict(base);cert.update(format='native-empty-source-typed-u-composition-v1',templates=base['templates']+added,roots=[new['name']],parent_certificate_sha256=BP,composition_supplier_sha256=CP,empty_source_function_supplier_sha256=FP,definitions={**base['definitions'],'NoApp_f31':NF,'EmptyClass_X11':ECX,'Fun_f31_X11_Y34':FUNF,'Fun_h3_X11_Z12':FUNH,'Compose_g32_f31_h3':COMP,'SourcePremise':HYP,'Composition_support_body':newi,'Composition_row_body':newr},function_instance_renaming={'3':31,'12':34},function_instance_template_names=frenames)
assert cert['templates'][:120]==original['templates'] and cert['terms'][:len(original['terms'])]==original['terms']
reader=H/'review_native_r00_erasure.py';prefix=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 prefix.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=prefix,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay'];done,sizes,depths,counts=replay(cert)
negative=[]
for mode in ('drop_empty_class','drop_function','wrong_source_call','wrong_function_call','wrong_composition_call','wrong_support_GEN','wrong_row_GEN','drop_guard','wrong_imported_endpoint','open_HYP','circular_MP','wrong_output'):
 bad=copy.deepcopy(cert);last=bad['templates'][-1]
 def addI(a,b):
  bad['terms'].append(['I',a,b]);return len(bad['terms'])-1
 if mode=='drop_empty_class':last['output']=addI(FUNF,terms[last['output']][2])
 elif mode=='drop_function':last['output']=addI(ECX,terms[last['output']][2])
 elif mode=='wrong_source_call':next(r for r in last['proof'] if r['rule']=='CALL' and r['args'][0]=='emptySupportedPUEmptyClassExistsFixed')['args'][0]='emptySupportedPUClassExistsFixed'
 elif mode=='wrong_function_call':next(r for r in last['proof'] if r['rule']=='CALL' and r['args'][0]==frenames['emptyClassForcesFunctionGraphEmptyFixed'])['args'][0]=frenames['emptyClassForcesRangeGraphEmptyFixed']
 elif mode=='wrong_composition_call':next(r for r in last['proof'] if r['rule']=='CALL' and r['args'][0]=='emptyGraphsGiveCompositionFixed')['args'][0]='emptyCompositionInnerBinderAlignmentFixed'
 elif mode in ('wrong_support_GEN','wrong_row_GEN'):
  a,b=(14,3) if mode=='wrong_support_GEN' else (3,14)
  next(r for r in last['proof'] if r['rule']=='GEN' and r['args'][0]==num(a))['args'][0]=num(b)
 elif mode=='drop_guard':last['disequalities']=last['disequalities'][1:]
 elif mode=='wrong_imported_endpoint':bad['templates'][-3]['output']=FUNF
 elif mode=='open_HYP':last['proof'][0]['rule']='HYP'
 elif mode=='circular_MP':
  at=next(i for i,r in enumerate(last['proof']) if r['rule']=='MP');last['proof'][at]['args'][0]=at
 else:last['output']=EX(num(3),oldr)
 try:replay(bad)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20
assert hashlib.sha256(raw).hexdigest()=='e9215ffe5323431d63b80a01915a2b6bc904a9f2ac8994e7d7a7feba66756bca'
out=Path(__file__).resolve().parent/'native-empty-source-typed-u-composition-certificate.json'
assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'NATIVE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'bytes':len(raw),'templates':len(cert['templates']),'terms':len(terms),'builder_nodes':len(nodes),'negative_controls':negative,'new_root_rows':len(new['proof']),'tree_nodes':sizes[new['name']],'tree_depth':depths[new['name']],'guards':len(new['disequalities']),'free_labels':sorted(fv(new['output'])),'scope':'Exact old fixed-label typed-U composition witness from an empty source class. Retains the same actual h3/support14 witness. Does not supply the hygienic X0 alpha bridge, cardinal D/J/Zero, or a kernel theorem.'}
out=out.with_name('native-empty-source-typed-u-composition-check.json');assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))