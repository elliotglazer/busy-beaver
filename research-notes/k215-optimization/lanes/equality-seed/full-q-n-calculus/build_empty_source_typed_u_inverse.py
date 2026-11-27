from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
start=time.monotonic()
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
prior=ROOT/'review/q218-u-integration/build_empty_source_typed_u_composition.py'
assert hashlib.sha256(prior.read_bytes()).hexdigest()=='b881ec1806300c17deee909237e35198e4a87f6f2a195d16d473c02234954530'
tree=ast.parse(prior.read_text());cut=next(i for i,t in enumerate(tree.body) if isinstance(t,ast.Assign) and isinstance(t.targets[0],ast.Name) and t.targets[0].id=='mc')
exec(compile(ast.Module(body=tree.body[:cut],type_ignores=[]),str(prior)+'-initialization','exec'))
IP='fb8cd46e4fc7a39d3778e5b8d3c506ff92a951b228f65610f176e51406576798'
invsource=load(M/'native-empty-bijection-target-certificate.json',IP)
names=['emptyClassForcesRangeGraphEmptyFixed','emptyClassForcesFunctionGraphEmptyFixed','emptyGraphHasNoPreimageFixed','emptySurjectionHasEmptyTargetFixed','emptyBijectionHasEmptyTargetFixed']
mt=import_schemas(invsource,names)
u,v,j,h,f,X,Y,fresh=map(num,(6,7,13,3,31,11,12,33))
NH=base['definitions']['NoApp_empty3'];ECX=mt(invsource['definitions']['EmptyClass_X']);ECY=mt(invsource['definitions']['EmptyClass_Y']);BIJ3=mt(invsource['definitions']['Bij_fXY'])
assert NH==mt(invsource['definitions']['NoApp'])
@lru_cache(None)
def ui(A,x,y):
 B=subst(A,x,y);edge=E(num(y),num(x))
 sw=mp(call('exchange',edge,A,B),transport(A,x,y)[0])
 return apps(call('nativeSpecializationQuantifiedInputs',num(x),num(y),A,B),gen(num(x),sw),gen(num(x),vac(B,x)))
@lru_cache(None)
def alpha(A,x,y):
 assert y not in labels(A)
 q=Q(num(x),A)
 out=compose(vac(q,y),lift(num(y),ui(A,x,y)))
 assert nodes[out][2]==I(q,Q(num(y),subst(A,x,y)))
 return out
def save(name,p):
 ss=export(name,(),p,diseq=[list(a) for a in sorted(required(p))])
 assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in ss['disequalities'])
 added.append(ss);return ss
HP3=AND(ECX,BIJ3);hh=hyp(HP3);exx=neg_imp_left(hh);bij=right(hh)
nf3=apps(call('emptyClassForcesFunctionGraphEmptyFixed'),exx,neg_imp_left(bij))
ey=mp(call('emptyBijectionHasEmptyTargetFixed'),hh)
closed=abstract(hh,intro(nf3,ey));A=nodes[closed][2]
spec=mp(ui(A,3,31),gen(h,closed))
HYP=subst(HP3,3,31);NF=subst(NH,3,31);BIJF=subst(BIJ3,3,31)
RangeF=allD(u,allD(v,I(App(f,u,v),AND(App(X,u,u),App(Y,v,v)))))
UniqueF=allD(j,I(App(f,u,j),Nb(j,v)))
TotalF=allD(u,I(App(X,u,u),exD(v,AND(App(f,u,v),UniqueF))))
InjF=allD(u,allD(v,I(App(f,u,v),allD(j,I(App(f,j,v),Nb(j,u))))))
OntoF=allD(v,I(App(Y,v,v),exD(u,App(f,u,v))))
assert BIJF==AND(AND(RangeF,TotalF),AND(InjF,OntoF))
assert HYP==AND(ECX,BIJF) and NF==allD(u,allD(v,N(App(f,u,v))))
assert nodes[spec][2]==I(HYP,AND(NF,ECY))
save('emptyBijectionF31HasEmptyGraphAndTargetFixed',spec)
def imp_context(C,p):
 a,b=terms[nodes[p][2]][1:];hc=hyp(I(C,a));hC=hyp(C)
 return abstract(hc,abstract(hC,mp(p,mp(hc,hC))))
def commute_allD(a,b,A):
 Da,Db=Dom(a),Dom(b);B=I(Db,A);G=Q(b,I(Da,B))
 hn=hyp(N(Da));hd=hyp(Da)
 nl=abstract(hn,abstract(hd,explode(mp(hn,hd),B)))
 negative=compose(neg_vac(b,Da,vac(Da,terms[b][1])),lift(b,nl))
 positive=lift(b,call('k',B,Da))
 hh=hyp(I(Da,Q(b,B)));hng=hyp(N(G))
 pa=dne(mp(contra(negative),hng));pg=mp(positive,mp(hh,pa))
 push=abstract(hh,dne(abstract(hng,mp(hng,pg))))
 C=I(Da,B);commuted=compose(lift(a,push),ax('H2',a,b,C))
 hc=hyp(C);hb=hyp(Db);ha=hyp(Da)
 point=abstract(hc,abstract(hb,abstract(ha,apps(hc,ha,hb))))
 hqc=hyp(Q(a,C));hb=hyp(Db)
 out=forall_mp(a,mp(vac(Db,terms[a][1]),hb),mp(lift(a,point),hqc))
 restore=abstract(hqc,abstract(hb,out))
 result=compose(commuted,lift(b,restore))
 assert nodes[result][2]==I(allD(a,allD(b,A)),allD(b,allD(a,A)))
 return result
inner=I(Dom(v),N(App(h,u,v)))
s1=lift(u,imp_context(Dom(u),alpha(inner,7,33)))
n1=terms[nodes[s1][2]][2]
assert n1==allD(u,allD(fresh,N(App(h,u,fresh))))
s2=alpha(terms[n1][2],6,7)
n2=terms[nodes[s2][2]][2]
assert n2==allD(v,allD(fresh,N(App(h,v,fresh))))
s3=lift(v,imp_context(Dom(v),alpha(I(Dom(fresh),N(App(h,v,fresh))),33,6)))
s4=commute_allD(v,u,N(App(h,v,u)))
transpose=compose(compose(compose(s1,s2),s3),s4)
NT=allD(u,allD(v,N(App(h,v,u))))
assert nodes[transpose][2]==I(NH,NT)
save('emptyGraphHasEmptyTransposeFixed',transpose)
ecx7=alpha(I(Dom(u),N(App(X,u,u))),6,7)
ecy6=alpha(I(Dom(v),N(App(Y,v,v))),7,6)
RangeH=allD(u,allD(v,I(App(h,u,v),AND(App(Y,u,u),App(X,v,v)))))
UniqueH=allD(j,I(App(h,u,j),Nb(j,v)))
TotalH=allD(u,I(App(Y,u,u),exD(v,AND(App(h,u,v),UniqueH))))
InjH=allD(u,allD(v,I(App(h,u,v),allD(j,I(App(h,j,v),Nb(j,u))))))
OntoH=allD(v,I(App(X,v,v),exD(u,App(h,u,v))))
BIJH=AND(AND(RangeH,TotalH),AND(InjH,OntoH))
def neg_explosion(A,B):
 hn=hyp(N(A));ha=hyp(A)
 return abstract(hn,abstract(ha,explode(mp(hn,ha),B)))
rng=lift_allD(u,lift_allD(v,neg_explosion(App(h,u,v),AND(App(Y,u,u),App(X,v,v)))))
tot=lift_allD(u,neg_explosion(App(Y,u,u),exD(v,AND(App(h,u,v),UniqueH))))
inj=lift_allD(u,lift_allD(v,neg_explosion(App(h,u,v),allD(j,I(App(h,j,v),Nb(j,u))))))
onto=lift_allD(v,neg_explosion(App(X,v,v),exD(u,App(h,u,v))))
hn=hyp(NH);hx=hyp(ECX);hy=hyp(ECY)
br=intro(intro(mp(rng,hn),mp(tot,mp(ecy6,hy))),intro(mp(inj,hn),mp(onto,mp(ecx7,hx))))
revbij=abstract(hn,abstract(hx,abstract(hy,br)))
assert nodes[revbij][2]==I(NH,I(ECX,I(ECY,BIJH)))
save('emptyGraphIsReverseBijectionFixed',revbij)
def liftD2(z,p):
 A,bc=terms[nodes[p][2]][1:];B,C=terms[bc][1:]
 ha=hyp(I(Dom(z),A));hb=hyp(I(Dom(z),B));hd=hyp(Dom(z))
 local=abstract(ha,abstract(hb,abstract(hd,apps(p,mp(ha,hd),mp(hb,hd)))))
 qa=hyp(allD(z,A));qb=hyp(allD(z,B))
 return abstract(qa,abstract(qb,forall_mp(z,qb,forall_mp(z,qa,gen(z,local)))))
Af=App(f,u,v);Bh=App(h,v,u);PNT=iff(Bh,Af)
hnf=hyp(N(Af));hnh=hyp(N(Bh));hb=hyp(Bh);ha=hyp(Af)
fw=abstract(hb,explode(mp(hnh,hb),Af));rv=abstract(ha,explode(mp(hnf,ha),Bh))
point=abstract(hnf,abstract(hnh,intro(fw,rv)))
both=liftD2(u,liftD2(v,point));INV=allD(u,allD(v,PNT))
hnf=hyp(NF);hnh=hyp(NH)
pr=abstract(hnf,abstract(hnh,apps(both,hnf,mp(call('emptyGraphHasEmptyTransposeFixed'),hnh))))
assert nodes[pr][2]==I(NF,I(NH,INV))
save('emptyGraphsGiveInverseFixed',pr)
def split(i):
 z=terms[i];assert z[0]=='I' and z[2]==F
 z=terms[z[1]];n=terms[z[2]];assert z[0]==n[0]=='I' and n[2]==F
 return z[1],n[1]
oldi=base['definitions']['PUEmptyClass_support_body'];oldr=base['definitions']['PUEmptyClass_row_body']
tail=oldi
for _ in range(6):_,tail=split(tail)
assert tail==NH
d3,e14=split(oldr);assert e14==EX(num(14),oldi)
newi=AND(oldi,AND(BIJH,INV));newr=AND(d3,EX(num(14),newi))
hh=hyp(HYP);oi=hyp(oldi);hn=oi
for _ in range(6):hn=right(hn)
nt=mp(call('emptyBijectionF31HasEmptyGraphAndTargetFixed'),hh)
nf=neg_imp_left(nt);ey=right(nt);exx=neg_imp_left(hh)
bh=apps(call('emptyGraphIsReverseBijectionFixed'),hn,exx,ey)
iv=apps(call('emptyGraphsGiveInverseFixed'),nf,hn)
locali=abstract(hh,abstract(oi,intro(oi,intro(bh,iv))))
emap14=apps(call('conditionalExistentialMapWithVacuity',num(14),HYP,oldi,newi),gen(num(14),locali),vac(HYP,14))
hh=hyp(HYP);hr=hyp(oldr)
rmap=abstract(hh,abstract(hr,intro(neg_imp_left(hr),apps(emap14,hh,right(hr)))))
emap3=apps(call('conditionalExistentialMapWithVacuity',h,HYP,oldr,newr),gen(h,rmap),vac(HYP,3))
source=call('emptySupportedPUEmptyClassExistsFixed');hh=hyp(HYP)
proof=abstract(hh,apps(emap3,hh,source))
assert nodes[proof][2]==I(HYP,EX(h,newr))
new=save('emptySourceHasTypedUInverseWitnessFixed',proof)
cert=dict(base);cert.update(format='native-empty-source-typed-u-inverse-v1',templates=base['templates']+added,roots=[new['name']],parent_certificate_sha256=BP,empty_target_supplier_sha256=IP,definitions={**base['definitions'],'EmptyClass_X11':ECX,'EmptyClass_Y12':ECY,'Bij_f31_X11_Y12':BIJF,'NoApp_f31':NF,'NoApp_h3_transpose':NT,'Bij_h3_Y12_X11':BIJH,'Inverse_h3_f31':INV,'SourcePremise':HYP,'Inverse_support_body':newi,'Inverse_row_body':newr})
assert cert['templates'][:120]==original['templates'] and cert['terms'][:len(original['terms'])]==original['terms']
reader=H/'review_native_r00_erasure.py';prefix=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 prefix.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=prefix,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay'];done,sizes,depths,counts=replay(cert)

negative=[]
for mode in ('drop_empty_source','drop_bijection','wrong_actual_source','wrong_source_GEN','wrong_transpose_H2','wrong_alpha_GEN','wrong_inverse_orientation','wrong_reverse_bijection','wrong_support_GEN','wrong_row_GEN','drop_guard','open_HYP','circular_MP'):
 bad=copy.deepcopy(cert);last=bad['templates'][-1];byname={s['name']:s for s in bad['templates']}
 pool={tuple(t):i for i,t in enumerate(bad['terms'])}
 def add(k,*a):
  t=(k,*a)
  if t not in pool:pool[t]=len(bad['terms']);bad['terms'].append(list(t))
  return pool[t]
 if mode=='drop_empty_source':last['output']=add('I',BIJF,terms[last['output']][2])
 elif mode=='drop_bijection':last['output']=add('I',ECX,terms[last['output']][2])
 elif mode=='wrong_actual_source':next(r for r in last['proof'] if r['rule']=='CALL' and r['args'][0]=='emptySupportedPUEmptyClassExistsFixed')['args'][0]='emptySupportedPUClassExistsFixed'
 elif mode=='wrong_source_GEN':next(r for r in byname['emptyBijectionF31HasEmptyGraphAndTargetFixed']['proof'] if r['rule']=='GEN' and r['args'][0]==h)['args'][0]=f
 elif mode=='wrong_transpose_H2':
  rr=next(r for r in byname['emptyGraphHasEmptyTransposeFixed']['proof'] if r['rule']=='H2');rr['args'][0],rr['args'][1]=rr['args'][1],rr['args'][0]
 elif mode=='wrong_alpha_GEN':next(r for r in byname['emptyGraphHasEmptyTransposeFixed']['proof'] if r['rule']=='GEN' and r['args'][0]==v)['args'][0]=fresh
 elif mode in ('wrong_inverse_orientation','wrong_reverse_bijection'):
  if mode=='wrong_inverse_orientation':
   ah=App(h,u,v);af=App(f,u,v);fw=add('I',ah,af);rv=add('I',af,ah)
   pt=add('I',add('I',fw,add('I',rv,F)),F)
   replacement=add('Q',u,add('I',Dom(u),add('Q',v,add('I',Dom(v),pt))));target=INV
  else:replacement=BIJF;target=BIJH
  @lru_cache(None)
  def change(i):
   if i==target:return replacement
   t=terms[i]
   return add(t[0],change(t[1]),change(t[2])) if t[0] in ('I','Q','R','E') else add(*t)
  last['output']=change(last['output'])
 elif mode in ('wrong_support_GEN','wrong_row_GEN'):
  a,b=(14,3) if mode=='wrong_support_GEN' else (3,14)
  next(r for r in last['proof'] if r['rule']=='GEN' and r['args'][0]==num(a))['args'][0]=num(b)
 elif mode=='drop_guard':last['disequalities']=last['disequalities'][1:]
 elif mode=='open_HYP':last['proof'][0]['rule']='HYP'
 else:
  n=next(i for i,r in enumerate(last['proof']) if r['rule']=='MP');last['proof'][n]['args'][0]=n
 try:replay(bad)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20
assert hashlib.sha256(raw).hexdigest()=='f5b2bb840d39ae21fc4f3e67848bf4c143dc8c582f17c71d754aadf7493d0e0e'
assert time.monotonic()-start<25
out=Path(__file__).resolve().parent/'native-empty-source-typed-u-inverse-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'NATIVE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'bytes':len(raw),'templates':len(cert['templates']),'terms':len(terms),'builder_nodes':len(nodes),'elapsed_seconds':time.monotonic()-start,'negative_controls':negative,'new_roots':{s['name']:{'rows':len(s['proof']),'tree_nodes':sizes[s['name']],'depth':depths[s['name']],'guards':len(s['disequalities'])} for s in added[5:]},'free_labels':sorted(fv(new['output'])),'scope':'Actual old fixed-label typed U inverse witness; retained same row3/support14 and all earlier properties. Source f31 obtained by GEN/UI, transpose by explicit alpha/H2. No hygienic X0 conversion, full cardinal D/J, or kernel completion.'}
out=out.with_name('native-empty-source-typed-u-inverse-check.json');assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))

