from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,json,hashlib
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
prior=ROOT/'review/q218-u-integration/build_empty_source_typed_u_composition.py'
assert hashlib.sha256(prior.read_bytes()).hexdigest()=='b881ec1806300c17deee909237e35198e4a87f6f2a195d16d473c02234954530'
tree=ast.parse(prior.read_text())
cut=next(i for i,t in enumerate(tree.body) if isinstance(t,ast.Assign) and isinstance(t.targets[0],ast.Name) and t.targets[0].id=='mc')
exec(compile(ast.Module(body=tree.body[:cut],type_ignores=[]),str(prior)+'-initialization','exec'))
assert len(base['templates'])==120 and not added and not nodes
FP='e9215ffe5323431d63b80a01915a2b6bc904a9f2ac8994e7d7a7feba66756bca'
fun=load(D/'native-empty-source-typed-u-composition-certificate.json',FP)
mt=import_schemas(fun,['emptyGraphIsFunctionFromEmptyClassFixed'])
s=added[0]
u,v,j,h,X,Y,y=map(num,(6,7,13,3,11,12,34))
NH=base['definitions']['NoApp_empty3'];ECX=allD(u,N(App(X,u,u)))
assert NH==allD(u,allD(v,N(App(h,u,v))))
assert ECX==mt(fun['definitions']['EmptyClass_X11'])
RangeH=allD(u,allD(v,I(App(h,u,v),AND(App(X,u,u),App(Y,v,v)))))
UniqueH=allD(j,I(App(h,u,j),Nb(j,v)))
TotalH=allD(u,I(App(X,u,u),exD(v,AND(App(h,u,v),UniqueH))))
FUNH=AND(RangeH,TotalH)
assert FUNH==mt(fun['definitions']['Fun_h3_X11_Z12'])
assert s['output']==I(NH,I(ECX,FUNH))
Xu=App(X,u,u);HY=App(h,u,y)
hn=hyp(N(Xu));hx=hyp(Xu)
local=abstract(hn,abstract(hx,explode(mp(hn,hx),HY)))
constant=lift_allD(u,local)
CONST=allD(u,I(Xu,HY))
assert nodes[constant][2]==I(ECX,CONST)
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
newi=AND(oldi,AND(FUNH,CONST));newr=AND(d3,EX(num(14),newi))
he=hyp(ECX);oi=hyp(oldi);hn=oi
for _ in range(6):hn=right(hn)
assert nodes[hn][2]==NH
fnh=apps(call(s['name']),hn,he);cm=mp(constant,he)
locali=abstract(he,abstract(oi,intro(oi,intro(fnh,cm))))
assert nodes[locali][2]==I(ECX,I(oldi,newi))
emap14=apps(call('conditionalExistentialMapWithVacuity',num(14),ECX,oldi,newi),gen(num(14),locali),vac(ECX,14))
he=hyp(ECX);hr=hyp(oldr)
rmap=abstract(he,abstract(hr,intro(neg_imp_left(hr),apps(emap14,he,right(hr)))))
assert nodes[rmap][2]==I(ECX,I(oldr,newr))
emap3=apps(call('conditionalExistentialMapWithVacuity',num(3),ECX,oldr,newr),gen(num(3),rmap),vac(ECX,3))
source=call('emptySupportedPUEmptyClassExistsFixed');assert nodes[source][2]==EX(num(3),oldr)
he=hyp(ECX);proof=abstract(he,apps(emap3,he,source))
assert nodes[proof][2]==I(ECX,EX(num(3),newr))
new=export('emptySourceHasTypedUConstantMapWitnessFixed',(),proof,diseq=[list(a) for a in sorted(required(proof))])
assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for ss in (s,new) for a,b in ss['disequalities'])
cert=dict(base);cert.update(format='native-empty-source-typed-u-constant-map-v1',templates=base['templates']+[s,new],roots=[new['name']],parent_certificate_sha256=BP,empty_function_supplier_sha256=FP,definitions={**base['definitions'],'EmptyClass_X11':ECX,'Fun_h3_X11_Y12':FUNH,'Constant_h3_X11_y34':CONST,'Constant_support_body':newi,'Constant_row_body':newr},labels={'domain':1,'domain_binder':2,'empty_witness_row':3,'empty_witness_support':14,'source_class':11,'target_class':12,'target_point':34,'members':[6,7],'uniqueness_probe':13,'pair':5,'pair_auxiliaries':[8,9,10],'neighborhood_probe':100})
assert cert['templates'][:120]==original['templates'] and cert['terms'][:len(original['terms'])]==original['terms']
reader=H/'review_native_r00_erasure.py';prefix=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 prefix.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=prefix,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay'];done,sizes,depths,counts=replay(cert)
negative=[]
for mode in ('drop_empty_source','wrong_source_call','wrong_function_call','wrong_support_GEN','wrong_row_GEN','wrong_constant_point','drop_guard','wrong_function_endpoint','open_HYP','circular_MP','wrong_output'):
 bad=copy.deepcopy(cert);last=bad['templates'][-1]
 if mode=='drop_empty_source':last['output']=terms[last['output']][2]
 elif mode=='wrong_source_call':next(r for r in last['proof'] if r['rule']=='CALL' and r['args'][0]=='emptySupportedPUEmptyClassExistsFixed')['args'][0]='emptySupportedPUClassExistsFixed'
 elif mode=='wrong_function_call':next(r for r in last['proof'] if r['rule']=='CALL' and r['args'][0]==s['name'])['args'][0]='emptyApplicationsAreClassFixed'
 elif mode in ('wrong_support_GEN','wrong_row_GEN'):
  a,b=(14,3) if mode=='wrong_support_GEN' else (3,14)
  next(r for r in last['proof'] if r['rule']=='GEN' and r['args'][0]==num(a))['args'][0]=num(b)
 elif mode=='wrong_constant_point':
  pool={tuple(t):i for i,t in enumerate(bad['terms'])}
  def add(k,*a):
   t=(k,*a)
   if t not in pool:pool[t]=len(bad['terms']);bad['terms'].append(list(t))
   return pool[t]
  yy=add('NUM',35)
  @lru_cache(None)
  def changed(i):
   if i==y:return yy
   t=terms[i]
   return add(t[0],changed(t[1]),changed(t[2])) if t[0] in ('I','Q','R','E') else add(*t)
  last['output']=changed(last['output'])
 elif mode=='drop_guard':last['disequalities']=last['disequalities'][1:]
 elif mode=='wrong_function_endpoint':bad['templates'][-2]['output']=FUNH
 elif mode=='open_HYP':last['proof'][0]['rule']='HYP'
 elif mode=='circular_MP':
  at=next(i for i,r in enumerate(last['proof']) if r['rule']=='MP');last['proof'][at]['args'][0]=at
 else:last['output']=EX(num(3),oldr)
 try:replay(bad)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<2*2**20
assert hashlib.sha256(raw).hexdigest()=='32968b6cfcc4972141ecd02636ae3c2d004b4a02dab300dca65abe5e38be700a'
out=Path(__file__).resolve().parent/'native-empty-source-typed-u-constant-map-certificate.json'
assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'NATIVE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'bytes':len(raw),'templates':len(cert['templates']),'terms':len(terms),'builder_nodes':len(nodes),'negative_controls':negative,'new_root_rows':len(new['proof']),'tree_nodes':sizes[new['name']],'tree_depth':depths[new['name']],'guards':len(new['disequalities']),'free_labels':sorted(fv(new['output'])),'scope':'Exact old fixed-label constant map from an empty source, retaining the same actual h3/support14 and all D/Well/P/U/Cl/EmptyClass/NoApp properties. No hygienic-X0 conversion or global D/J claim.'}
out=out.with_name('native-empty-source-typed-u-constant-map-check.json');assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))