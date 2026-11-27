"""Exact Gamma11 instances and initial-relation parameter closures of empty filtering."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,json,hashlib,copy
H=Path(__file__).resolve().parent;W=H.parents[2]
parent=H/'native-empty-supported-filter-certificate.json';PIN='52cdd41dd8fd8322e5424f6b2484f3996aef5ba18b08b857c3d3ffac555797b9'
assert hashlib.sha256(parent.read_bytes()).hexdigest()==PIN
source=W/'lanes/equality-seed/full-q/concrete-interpretation/finite-comprehension-list.txt';SPIN='3782eb6fa0d7e0ec0e5dd0228e0bba1a9cb1cc980dd52c7c78ba743f4161f528';assert hashlib.sha256(source.read_bytes()).hexdigest()==SPIN
base=json.loads(parent.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=H/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
mod=ast.parse(builder.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
prior=H/'build-native-empty-row-supported-well.py';assert hashlib.sha256(prior.read_bytes()).hexdigest()=='560d6d90a97246fdb61ccc9e9ae36b279e13b78000fd3aac80a73c9f1b6e7925'
mod=ast.parse(prior.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef) and n.name in ('vac','required')],type_ignores=[]),str(prior),'exec'))
num=lambda n:T('NUM',n)
d,w,r,c,u,v,br,sc,q=[num(n) for n in (1,2,3,4,6,7,11,14,100)]
@lru_cache(None)
def rename(A,pairs):
 m=dict(pairs)
 if A in m:return m[A]
 t=terms[A]
 if t[0] in ('NUM','VAR'):return A
 return T(t[0],rename(t[1],pairs),rename(t[2],pairs))
def D(x):return Q(w,I(R(d,w),R(x,w)))
def allD(x,A):return Q(x,I(D(x),A))
def exD(x,A):return EX(x,AND(D(x),A))
def iff(A,B):return AND(I(A,B),I(B,A))
def nb(x,y):return AND(Q(q,iff(R(x,q),R(y,q))),Q(q,iff(R(q,x),R(q,y))))
def app(row,x,y):return rename(base['definitions']['App_ruv'],((r,row),(u,x),(v,y)))
def well(row,support):return rename(base['definitions']['Well_rc'],((r,row),(c,support)))
def intro(x,y):
 hh=hyp(I(nodes[x][2],N(nodes[y][2])))
 return abstract(hh,mp(mp(hh,x),y))
NB=base['definitions']['BoundNoApp'];G=base['definitions']['FilterMatrixParameter'];RowBody=base['definitions']['FilterRowBody']
Rr,Rs,Sr,Ss,Fr,Fs,Gr,Gs,ou,ov,z=[num(n) for n in (20,21,22,23,24,25,26,27,28,29,30)]
rx=app(Rr,u,v);sx=app(Sr,u,v)
gammas=[rx,N(rx),I(N(rx),sx),AND(rx,sx),nb(u,v),N(AND(nb(u,ou),nb(v,ov))),app(Rr,u,u),app(Rr,v,v),AND(nb(u,v),exD(z,AND(app(Rr,z,z),app(Sr,z,v)))),AND(nb(u,v),exD(z,AND(app(Rr,z,z),app(Sr,u,z)))),AND(nb(u,v),exD(z,AND(app(Fr,u,z),app(Gr,u,z))))]
params=[ [('rel',Rr,Rs)], [('rel',Rr,Rs)], [('rel',Rr,Rs),('rel',Sr,Ss)], [('rel',Rr,Rs),('rel',Sr,Ss)], [], [('obj',ou),('obj',ov)], [('rel',Rr,Rs)], [('rel',Rr,Rs)], [('rel',Rr,Rs),('rel',Sr,Ss)], [('rel',Rr,Rs),('rel',Sr,Ss)], [('rel',Fr,Fs),('rel',Gr,Gs)] ]
new=[];inst_roots=[]
for i,g in enumerate(gammas):
 pf=call('emptySupportedArbitraryFilterExistsFixed',g)
 expected=I(NB,rename(EX(r,RowBody),((G,g),)));assert nodes[pf][2]==expected
 ss=export('emptyGamma%02dFilterExistsFixed'%i,(),pf,diseq=[list(a) for a in sorted(required(pf))]);new.append(ss);inst_roots.append(ss['name'])
# One explicit paid vacuity schema supplies all genuinely fresh parameter labels.
zz=T('VAR','emptyGamma','parameterLabel');vp=vac(NB,zz)
new.append(export('boundEmptyParameterVacuity',(zz,),vp,diseq=[list(a) for a in sorted(required(vp))]))
def all_cond(label,pf):
 assert terms[nodes[pf][2]][0]=='I' and terms[nodes[pf][2]][1]==NB
 hh=hyp(NB);hd=hyp(D(label));local=abstract(hh,abstract(hd,mp(pf,hh)))
 return compose(call('boundEmptyParameterVacuity',label),lift(label,local))
def guarded(prem,pf):
 hh=hyp(NB);hg=hyp(prem)
 return abstract(hh,abstract(hg,mp(pf,hh)))
closed_roots=[];clause_formulas=[]
for i,ps in enumerate(params):
 pf=call(inst_roots[i]);expected=terms[nodes[pf][2]][2]
 for pp in reversed(ps):
  if pp[0]=='obj':pf=all_cond(pp[1],pf);expected=allD(pp[1],expected)
  else:
   _,row,support=pp;pf=guarded(well(row,support),pf);pf=all_cond(support,pf);pf=all_cond(row,pf)
   expected=allD(row,allD(support,I(well(row,support),expected)))
 assert nodes[pf][2]==I(NB,expected)
 ss=export('emptyGamma%02dClosureFixed'%i,(),pf,diseq=[list(a) for a in sorted(required(pf))]);new.append(ss);closed_roots.append(ss['name']);clause_formulas.append(expected)
# Ordered right-associated conjunction, no empty-conjunction convention.
hh=hyp(NB);parts=[mp(call(name),hh) for name in closed_roots];total=parts[-1];P0=clause_formulas[-1]
for pf,form in reversed(list(zip(parts[:-1],clause_formulas[:-1]))):total=intro(pf,total);P0=AND(form,P0)
final=abstract(hh,total);assert nodes[final][2]==I(NB,P0)
new.append(export('emptyInitialRelationHasP0Fixed',(),final,diseq=[list(a) for a in sorted(required(final))]))
cert=dict(base);cert.update(format='native-empty-gamma11-p0-v1',templates=base['templates']+new,roots=[*inst_roots,*closed_roots,'emptyInitialRelationHasP0Fixed'],parent_certificate_sha256=PIN,gamma_source_sha256=SPIN,
 definitions={**base['definitions'],'Gamma11':gammas,'GammaClauses':clause_formulas,'P0_bound11':P0},gamma_parameters=params)
# No proof changes: if necessary retain exactly the root-reachable fixed templates.
original_count=len(cert['templates']);byname={s['name']:s for s in cert['templates']};keep=set()
def visit(name):
 if name in keep:return
 keep.add(name)
 for row in byname[name]['proof']:
  if row['rule']=='CALL':visit(row['args'][0])
for name in cert['roots']:visit(name)
cert['templates']=[s for s in cert['templates'] if s['name'] in keep]
cert['retained_template_indices']=[i for i,s in enumerate(base['templates']+new) if s['name'] in keep]
assert all(s==byname[s['name']] for s in cert['templates'])
reader=H/'check-native-irreflexivity-r00.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env)
replay=env['check'];proved,sizes,depths,counts=replay(cert)
negative=[]
for mode in ('wrong_gamma0','wrong_gamma1','wrong_gamma8','omit_well','wrong_param_order','drop_empty','drop_guard'):
 bad=copy.deepcopy(cert);look={s['name']:s for s in bad['templates']}
 if mode.startswith('wrong_gamma'):
  i=int(mode[len('wrong_gamma'):]);rr=look[inst_roots[i]]['proof'][0];rr['args']=[rr['args'][0],[gammas[(i+1)%11]],rr['args'][2]]
 elif mode=='omit_well':look[closed_roots[0]]['output']=I(NB,allD(Rr,allD(Rs,terms[look[inst_roots[0]]['output']][2])))
 elif mode=='wrong_param_order':look[closed_roots[5]]['output']=I(NB,allD(ov,allD(ou,terms[look[inst_roots[5]]['output']][2])))
 elif mode=='drop_empty':look['emptyInitialRelationHasP0Fixed']['output']=P0
 else:look['emptyInitialRelationHasP0Fixed']['disequalities']=look['emptyInitialRelationHasP0Fixed']['disequalities'][1:]
 try:replay(bad)
 except (AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
for ss in new:
 if ss['name']=='boundEmptyParameterVacuity':continue
 assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in ss['disequalities'])
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<1048576,len(raw)
pout=H/'native-empty-gamma11-p0-certificate.json';assert not pout.exists();pout.write_bytes(raw)
rpt={'utc':datetime.now(timezone.utc).isoformat(),'status':'REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','parent_sha256':PIN,'source_sha256':SPIN,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'templates_before_prune':original_count,'templates':len(cert['templates']),
 'roots':{s['name']:{'compact_rows':len(s['proof']),'primitive_tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']],'guard_count':len(s['disequalities'])} for s in new},'negative_controls':negative,'scope':'Exact Gamma11 initial-domain P0 closure for an empty bound row11. No P/U/D/J or arithmetic zero claim.'}
pout=H/'native-empty-gamma11-p0-check.json';assert not pout.exists();pout.write_text(json.dumps(rpt,indent=2)+'\n');print(json.dumps(rpt))
