"""Actual native diagonal specialization of NoApp, then hereditary empty class."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];E0=W/'lanes/equality-seed/full-q-n-calculus';start=time.monotonic()
p=H/'native-empty-supported-subset-certificate.json';PIN='a3338054872fdf2839bb862761379229437eb6135f505c62f0fa848a35637b18';assert hashlib.sha256(p.read_bytes()).hexdigest()==PIN
base=json.loads(p.read_text());old=copy.deepcopy(base);terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=H/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
exec(compile(ast.Module(body=[n for n in ast.parse(builder.read_text()).body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0);num=lambda n:T('NUM',n)
helper=E0/'build-native-empty-union-p-witness.py';assert hashlib.sha256(helper.read_bytes()).hexdigest()=='b7ef269c6ac933fa9c209ac7d17df8a08501cd1cbc532725bf07b97d6d24c94b'
keep={'iff','Dom','allD','exD','Nb','Sing','Dbl','Pair','App','fv','labels','subst','apps','transport','vac','required'}
exec(compile(ast.Module(body=[n for n in ast.parse(helper.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in keep],type_ignores=[]),str(helper),'exec'))
s,u,v=map(num,(11,6,7));AS=App(s,u,v);DIAG=App(s,u,u)
NS=allD(u,allD(v,N(AS)));EC=allD(u,N(DIAG));NR=base['definitions']['NoApp'];SUB=base['definitions']['OtherSubsetOriginal']
assert AS==base['definitions']['OtherApp'] and NS==base['definitions']['OtherNoApp']
assert SUB==allD(u,allD(v,I(AS,App(num(3),u,v))))
AF=I(Dom(v),N(AS));BF=I(Dom(u),N(DIAG));assert subst(AF,7,6)==BF
# Actual R-only conditional transport, including the target6 already present
# in AS's first coordinate. No fresh-target or raw-E substitution is assumed.
tr=transport(AF,7,6)[0];e=E(u,v)
exchanged=mp(call('exchange',e,AF,BF),tr)
spec=apps(call('nativeSpecializationQuantifiedInputs',v,u,AF,BF),gen(v,exchanged),gen(v,vac(BF,7)))
assert nodes[spec][2]==I(Q(v,AF),BF)
# Preserve both exact D6 guards: the outer one supplies the inner UI guard.
hpart=hyp(I(Dom(u),Q(v,AF)));hd=hyp(Dom(u))
local=abstract(hpart,abstract(hd,mp(mp(spec,mp(hpart,hd)),hd)))
assert nodes[local][2]==I(I(Dom(u),Q(v,AF)),I(Dom(u),N(DIAG)))
hn=hyp(NS);proof=abstract(hn,forall_mp(u,hn,gen(u,local)))
assert nodes[proof][2]==I(NS,EC)
new=[]
def save(name,p):
 sc=export(name,(),p,diseq=[list(a) for a in sorted(required(p))]);assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in sc['disequalities']);new.append(sc);return sc
save('noApplicationsImpliesEmptyDiagonalClass11Fixed',proof)
hr=hyp(NR);hs=hyp(SUB)
ns=apps(call('emptyRelationHasOnlyEmptySubrelationsFixed'),hr,hs)
cor=abstract(hr,abstract(hs,mp(call(new[0]['name']),ns)))
assert nodes[cor][2]==I(NR,I(SUB,EC))
save('subrelationOfEmptyGraphHasEmptyClass11Fixed',cor)
cert=dict(base);cert.update(format='native-noapp-diagonal-class-v1',templates=base['templates']+new,roots=[sc['name'] for sc in new],parent_certificate_sha256=PIN,definitions={**base['definitions'],'OtherDiagonalApp':DIAG,'OtherEmptyClass':EC,'InnerOtherNegativeBody':AF,'SpecializedDiagonalBody':BF},meaning='NoApp_D(row11) -> EmptyClass_D(row11), and NoApp_D(row3)->Subset_D(row11,row3)->EmptyClass_D(row11). Exact old-label graph/domain syntax; not full row emptiness or cardinal D.')
assert cert['templates'][:111]==old['templates'] and cert['terms'][:len(old['terms'])]==old['terms']
reader=H/'check-native-irreflexivity-r00.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
prefix=[]
for n in ast.parse(reader.read_text()).body:
 if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Tuple):break
 prefix.append(n)
env={'__file__':str(reader)};exec(compile(ast.Module(body=prefix,type_ignores=[]),str(reader),'exec'),env);replay=env['check'];done,sizes,depths,counts=replay(cert)
negative=[]
for mode in ('omit_noapp','omit_subset','wrong_subset_direction','wrong_specialization_target','wrong_specialization_source','wrong_GEN','drop_guard','claim_row_empty','wrong_corollary_supplier','open_HYP','self_MP'):
 bad=copy.deepcopy(cert);a,b=bad['templates'][-2:];ts=bad['terms'];pool={tuple(t):j for j,t in enumerate(ts)}
 def term(*t):
  if t not in pool:pool[t]=len(ts);ts.append(list(t))
  return pool[t]
 if mode=='omit_noapp':a['output']=EC
 elif mode=='omit_subset':b['output']=term('I',NR,EC)
 elif mode=='wrong_subset_direction':b['output']=term('I',NS,term('I',SUB,EC))
 elif mode in ('wrong_specialization_target','wrong_specialization_source'):
  rr=next(rr for rr in a['proof'] if rr['rule']=='CALL' and rr['args'][0]=='nativeSpecializationQuantifiedInputs');rr['args'][1]=list(rr['args'][1]);rr['args'][1][1 if mode.endswith('target') else 0]=v if mode.endswith('target') else u
 elif mode=='wrong_GEN':next(rr for rr in a['proof'] if rr['rule']=='GEN' and rr['args'][0]==u)['args'][0]=v
 elif mode=='drop_guard':a['disequalities']=a['disequalities'][1:]
 elif mode=='claim_row_empty':a['output']=term('I',NS,term('Q',num(5),term('I',Dom(num(5)),term('I',term('R',s,num(5)),F))))
 elif mode=='wrong_corollary_supplier':next(rr for rr in b['proof'] if rr['rule']=='CALL' and rr['args'][0]=='emptyRelationHasOnlyEmptySubrelationsFixed')['args'][0]='emptyRelationSupportedSubsetClosureFixed'
 elif mode=='open_HYP':a['proof'][0]['rule']='HYP'
 else:
  j=next(j for j,rr in enumerate(a['proof']) if rr['rule']=='MP');a['proof'][j]['args'][0]=j
 try:replay(bad)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
assert time.monotonic()-start<25
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<2*1048576
out=H/'native-noapp-diagonal-class-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'NATIVE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'parent_sha256':PIN,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'bytes':len(raw),'templates':len(done),'terms':len(terms),'builder_nodes':len(nodes),'roots':{sc['name']:{'rows':len(sc['proof']),'tree_nodes':sizes[sc['name']],'tree_depth':depths[sc['name']],'guards':[[terms[a][1],terms[b][1]] for a,b in sc['disequalities']],'free_labels':sorted(fv(sc['output'])),'rules':dict(Counter(rr['rule'] for rr in sc['proof']))} for sc in new},'negative_controls':negative,'elapsed_seconds':time.monotonic()-start,'scope':'Exact old-label diagonal emptiness and hereditary diagonal emptiness, with paid native R-only specialization7->6. No full row emptiness, hygienic-X0/cardinal D/J or kernel theorem.'}
out=H/'native-noapp-diagonal-class-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
