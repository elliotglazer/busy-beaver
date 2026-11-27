"""Verify the fully expanded empty graph between two empty classes.
No relation witness, U membership, or arithmetic equality is assumed proved.
"""
from pathlib import Path
from datetime import datetime, timezone
from functools import lru_cache
from collections import Counter
import ast,copy,hashlib,json
H=Path(__file__).resolve().parent;M=H.parents[2]/'lanes/logical-basis/bb195-metatheory'
parent=M/'native-empty-supported-row-certificate.json'
PIN='abbc0db5586b933b23d1b152f59800dec8d35baa8a1c7ba9749fcd3c16c0af1b'
assert hashlib.sha256(parent.read_bytes()).hexdigest()==PIN
base=json.loads(parent.read_text());original=copy.deepcopy(base)
terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=M/'native-atom-alpha.py'
assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
exec(compile(ast.Module(body=[s for s in ast.parse(builder.read_text()).body if isinstance(s,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0);num=lambda n:T('NUM',n)
d,w,f,X,Y,p,u,v,ps,pt,k,q,j=[num(n) for n in (1,2,3,11,12,5,6,7,8,9,10,100,13)]
def iff(A,B):return AND(I(A,B),I(B,A))
def Dom(x):return Q(w,I(R(d,w),R(x,w)))
def allD(x,A):return Q(x,I(Dom(x),A))
def exD(x,A):return EX(x,AND(Dom(x),A))
def Nb(a,b):return AND(Q(q,iff(R(a,q),R(b,q))),Q(q,iff(R(q,a),R(q,b))))
def Sing(x,z):return allD(k,iff(R(z,k),Nb(k,x)))
def Dbl(x,y,z):return allD(k,iff(R(z,k),I(N(Nb(k,x)),Nb(k,y))))
def Pair(a,b):return exD(ps,exD(pt,AND(Sing(a,ps),AND(Dbl(a,b,pt),Dbl(ps,pt,p)))))
def App(row,a,b):return exD(p,AND(R(row,p),Pair(a,b)))
fuv=App(f,u,v);fuj=App(f,u,j);fjv=App(f,j,v)
Xu=App(X,u,u);Yv=App(Y,v,v)
NF=allD(u,allD(v,N(fuv)));EXX=allD(u,N(Xu));EYY=allD(v,N(Yv))
assert fuv==base['definitions']['App_ruv'] and NF==base['definitions']['NoApp']
Range=allD(u,allD(v,I(fuv,AND(Xu,Yv))))
unique=allD(j,I(fuj,Nb(j,v)))
Total=allD(u,I(Xu,exD(v,AND(fuv,unique))))
Inj=allD(u,allD(v,I(fuv,allD(j,I(fjv,Nb(j,u))))))
Onto=allD(v,I(Yv,exD(u,fuv)))
Fun=AND(Range,Total);Bij=AND(Fun,AND(Inj,Onto))
def intro(a,b):
 hh=hyp(I(nodes[a][2],N(nodes[b][2])))
 return abstract(hh,mp(mp(hh,a),b))
def neg_explosion(A,B):
 hn=hyp(N(A));ha=hyp(A)
 return abstract(hn,abstract(ha,explode(mp(hn,ha),B)))
def lift_allD(x,closed):
 assert not nodes[closed][3]
 X0,Y0=terms[nodes[closed][2]][1:]
 h=hyp(I(Dom(x),X0));hd=hyp(Dom(x))
 local=abstract(h,abstract(hd,mp(closed,mp(h,hd))))
 assert not nodes[local][3]
 qh=hyp(allD(x,X0))
 answer=abstract(qh,forall_mp(x,qh,gen(x,local)))
 assert nodes[answer][2]==I(allD(x,X0),allD(x,Y0))
 return answer
rng=lift_allD(u,lift_allD(v,neg_explosion(fuv,AND(Xu,Yv))))
tot=lift_allD(u,neg_explosion(Xu,exD(v,AND(fuv,unique))))
inj=lift_allD(u,lift_allD(v,neg_explosion(fuv,allD(j,I(fjv,Nb(j,u))))))
onto=lift_allD(v,neg_explosion(Yv,exD(u,fuv)))
assert nodes[rng][2]==I(NF,Range)
assert nodes[tot][2]==I(EXX,Total)
assert nodes[inj][2]==I(NF,Inj)
assert nodes[onto][2]==I(EYY,Onto)
hf=hyp(NF);hx=hyp(EXX);hy=hyp(EYY)
full=intro(intro(mp(rng,hf),mp(tot,hx)),intro(mp(inj,hf),mp(onto,hy)))
proof=abstract(hf,abstract(hx,abstract(hy,full)))
assert nodes[proof][2]==I(NF,I(EXX,I(EYY,Bij)))
new=export('emptyGraphIsBijectionBetweenEmptyClassesFixed',(),proof)
assert new['guards']==new['disequalities']==[]
cert=dict(base)
cert.update(format='native-empty-bijection-v1',templates=base['templates']+[new],roots=[new['name']],parent_certificate_sha256=PIN,
 definitions=dict(base['definitions'],App_fuj=fuj,App_fjv=fjv,Class_Xu=Xu,Class_Yv=Yv,EmptyClass_X=EXX,EmptyClass_Y=EYY,Range_fXY=Range,Unique_fuv=unique,TotalUnique_fX=Total,Injective_f=Inj,Onto_fY=Onto,Fun_fXY=Fun,Bij_fXY=Bij),
 labels=dict(base['labels'],class_X_row=11,class_Y_row=12,unique_injective_probe=13),
 meaning='NoApp_D(f3) -> EmptyClass_D(X11) -> EmptyClass_D(Y12) -> Bij_D(f3,X11,Y12). Conditional graph verification; no Well/U/Cl membership or graph existence is supplied.')
assert cert['templates'][:-1]==original['templates'] and cert['terms'][:len(original['terms'])]==original['terms']
reader=H/'review_native_r00_erasure.py';prefix=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 prefix.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=prefix,type_ignores=[]),str(reader),'exec'),env)
replay=env['ns']['replay'];proved,sizes,depths,counts=replay(cert)
@lru_cache(None)
def fv(i):
 z=terms[i]
 if z[0]=='NUM':return frozenset()
 if z[0]=='R':
  assert all(terms[a][0]=='NUM' for a in z[1:]);return frozenset(terms[a][1] for a in z[1:])
 if z[0]=='I':return fv(z[1])|fv(z[2])
 if z[0]=='Q':
  assert terms[z[1]][0]=='NUM';return fv(z[2])-{terms[z[1]][1]}
 raise AssertionError(z)
assert fv(new['output'])=={1,3,11,12}
negative=[]
for mode in ('drop_empty_graph','drop_empty_X','drop_empty_Y','change_outer_binder','change_inner_binder','open_HYP','circular_MP','wrong_endpoint'):
 bad=copy.deepcopy(cert);ss=bad['templates'][-1];pool={tuple(z):i for i,z in enumerate(bad['terms'])}
 def add(k,*a):
  z=(k,*a)
  if z not in pool:pool[z]=len(bad['terms']);bad['terms'].append(list(z))
  return pool[z]
 if mode=='drop_empty_graph':ss['output']=add('I',EXX,add('I',EYY,Bij))
 elif mode=='drop_empty_X':ss['output']=add('I',NF,add('I',EYY,Bij))
 elif mode=='drop_empty_Y':ss['output']=add('I',NF,add('I',EXX,Bij))
 elif mode.startswith('change_'):
  target=u if mode=='change_outer_binder' else v
  rr=next(r0 for r0 in ss['proof'] if r0['rule']=='GEN' and r0['args'][0]==target);rr['args'][0]=j
 elif mode=='open_HYP':ss['proof'][0]['rule']='HYP'
 elif mode=='circular_MP':
  n=next(n for n,r0 in enumerate(ss['proof']) if r0['rule']=='MP');ss['proof'][n]['args'][0]=n
 else:ss['output']=add('I',NF,add('I',EXX,add('I',EYY,Range)))
 for n,z in enumerate(bad['terms']):
  if z[0] in ('I','Q','R','E'):assert 0<=z[1]<n and 0<=z[2]<n
 try:replay(bad)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<1048576
out=H/'native-empty-bijection-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'SOURCE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW',
 'parent_sha256':PIN,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'certificate_bytes':len(raw),'templates':len(cert['templates']),'new_root_rows':len(new['proof']),
 'new_rules':dict(Counter(r0['rule'] for r0 in new['proof'])),'new_tree_nodes':sizes[new['name']],'new_tree_depth':depths[new['name']],
 'new_library_max_tree_nodes':max(sizes.values()),'free_labels':sorted(fv(new['output'])),
 'negative_controls_with_valid_term_pools':negative,
 'scope':'Local expanded empty-bijection verification only. No U-typed graph witness, arithmetic EqD, final Z2, kernel theorem or merged-library bounds.'}
out=H/'native-empty-bijection-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
