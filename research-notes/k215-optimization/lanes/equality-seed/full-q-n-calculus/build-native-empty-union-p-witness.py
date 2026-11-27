"""Bounded exact P-typed union witness with empty; no numeric expansion."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
from collections import Counter
import ast,copy,hashlib,json
H=Path(__file__).resolve().parent;ROOT=H.parents[2];M=ROOT/'lanes/logical-basis/bb195-metatheory'
BP='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'
PP='845078a073f85ff0dcaf6224f772a397d081b8fb91cbdcca8911d131ae2c0042'
basepath=M/'native-r-only-library-q218.json';ppath=M/'native-empty-p-domain-certificate.json'
assert hashlib.sha256(basepath.read_bytes()).hexdigest()==BP
assert hashlib.sha256(ppath.read_bytes()).hexdigest()==PP
base=json.loads(basepath.read_text());old=copy.deepcopy(base);source=json.loads(ppath.read_text())
terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=M/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
exec(compile(ast.Module(body=[n for n in ast.parse(builder.read_text()).body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0);num=lambda n:T('NUM',n)
@lru_cache(None)
def import_term(i):
 t=source['terms'][i]
 return T(t[0],import_term(t[1]),import_term(t[2])) if t[0] in ('I','Q','R','E') else T(*t)
original_map=next(s for s in source['templates'] if s['name']=='conditionalExistentialMapWithVacuity')
s=copy.deepcopy(original_map)
for key in ('parameters',):s[key]=[import_term(i) for i in s[key]]
s['output']=import_term(s['output'])
for key in ('guards','disequalities'):s[key]=[[import_term(a),import_term(b)] for a,b in s.get(key,[])]
for rr in s['proof']:
 rr['formula']=import_term(rr['formula']);a=rr['args'];k=rr['rule']
 if k=='CALL':rr['args']=[a[0],[import_term(i) for i in a[1]],a[2]]
 elif k in ('MP','CODE_ALIAS_R00'):pass
 elif k=='GEN':rr['args']=[import_term(a[0]),a[1]]
 elif k=='R8':rr['args']=[*[import_term(i) for i in a[:4]],a[4]]
 else:rr['args']=[import_term(i) for i in a]
assert all(r['args'][0] in schemas for r in s['proof'] if r['rule']=='CALL')
schemas[s['name']]=s;templates=base['templates']+[s]
def iff(a,b):return AND(I(a,b),I(b,a))
def Dom(x):return Q(num(2),I(R(num(1),num(2)),R(x,num(2))))
def allD(x,a):return Q(x,I(Dom(x),a))
def exD(x,a):return EX(x,AND(Dom(x),a))
def Nb(a,b):
 q=num(100);return AND(Q(q,iff(R(a,q),R(b,q))),Q(q,iff(R(q,a),R(q,b))))
def Sing(a,z):
 k=num(10);return allD(k,iff(R(z,k),Nb(k,a)))
def Dbl(a,b,z):
 k=num(10);return allD(k,iff(R(z,k),I(N(Nb(k,a)),Nb(k,b))))
def Pair(a,b,p):
 s,t=num(8),num(9);return exD(s,exD(t,AND(Sing(a,s),AND(Dbl(a,b,t),Dbl(s,t,p)))))
def App(row,a,b):
 p=num(5);return exD(p,AND(R(row,p),Pair(a,b,p)))
u,v=map(num,(6,7))
def Well(row,support):
 p=num(5);return allD(p,allD(u,allD(v,I(AND(R(row,p),Pair(u,v,p)),AND(R(support,u),R(support,v))))))
def Sub(row,bound):return allD(u,allD(v,I(App(row,u,v),App(bound,u,v))))
p0=import_term(source['definitions']['P0_bound11'])
def P(row):return allD(num(11),allD(num(12),I(Well(num(11),num(12)),I(Sub(num(11),row),p0))))
assert P(num(3))==import_term(source['definitions']['P_row3'])
@lru_cache(None)
def fv(i):
 t=terms[i]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':
  assert all(terms[j][0]=='NUM' and terms[j][1]>0 for j in t[1:]);return frozenset(terms[j][1] for j in t[1:])
 if t[0]=='I':return fv(t[1])|fv(t[2])
 assert t[0]=='Q' and terms[t[1]][0]=='NUM';return fv(t[2])-{terms[t[1]][1]}
@lru_cache(None)
def labels(i):
 t=terms[i]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':return frozenset(terms[j][1] for j in t[1:])
 if t[0]=='I':return labels(t[1])|labels(t[2])
 assert t[0]=='Q';return labels(t[2])|{terms[t[1]][1]}
@lru_cache(None)
def subst(i,x,y):
 if x==y or x not in fv(i):return i
 t=terms[i]
 if t[0]=='R':return R(*(num(y) if terms[j][1]==x else j for j in t[1:]))
 if t[0]=='I':return I(subst(t[1],x,y),subst(t[2],x,y))
 assert t[0]=='Q';z=terms[t[1]][1];assert z!=x and z!=y,('unsafe specialization',z,x,y)
 return Q(t[1],subst(t[2],x,y))
assert subst(P(num(3)),3,40)==P(num(40))
assert subst(P(num(42)),42,40)==P(num(40))
def apps(p,*args):
 for a in args:p=mp(p,a)
 return p
@lru_cache(None)
def transport(i,x,y):
 j=subst(i,x,y);h=E(num(y),num(x));t=terms[i]
 if i==j:f=r=call('conditionalIdentity',h,i)
 elif t[0]=='R':
  a,b=(terms[z][1] for z in t[1:])
  if a==b==x:k='Diagonal';args=(num(x),num(y))
  elif a==x:k='First';args=(num(x),num(y),num(b))
  else:assert b==x;k='Second';args=(num(x),num(y),num(a))
  f=call('rAtom'+k+'Forward',*args);r=call('rAtom'+k+'Reverse',*args)
 elif t[0]=='I':
  a,b=t[1:];aa,bb=terms[j][1:];af,ar=transport(a,x,y);bf,br=transport(b,x,y)
  f=apps(call('conditionalImplicationForward',h,a,aa,b,bb),ar,bf)
  r=apps(call('conditionalImplicationReverse',h,a,aa,b,bb),af,br)
 else:
  assert t[0]=='Q';z=terms[t[1]][1];assert z!=x and z!=y
  f0,r0=transport(t[2],x,y);body2=terms[j][2]
  f=mp(call('primitiveEqualityForallLift',num(x),num(y),num(z),t[2],body2),gen(num(z),f0))
  r=mp(call('primitiveEqualityForallLift',num(x),num(y),num(z),body2,t[2]),gen(num(z),r0))
 assert nodes[f][2]==I(h,I(i,j)) and nodes[r][2]==I(h,I(j,i))
 assert not nodes[f][3] and not nodes[r][3]
 return f,r
@lru_cache(None)
def vac(i,z):
 assert z not in labels(i)
 t=terms[i];nz=num(z)
 if t[0]=='NUM':out=call('falsityVacuity',nz)
 elif t[0]=='R':out=call('primitiveMembershipVacuity',t[1],t[2],nz)
 elif t[0]=='I':out=apps(call('implicationVacuityQuantifiedAntecedent',nz,t[1],t[2]),gen(nz,vac(t[1],z)),vac(t[2],z))
 else:
  assert t[0]=='Q' and terms[t[1]][1]!=z
  out=mp(call('quantifierVacuityQuantifiedInput',t[1],nz,t[2]),gen(t[1],vac(t[2],z)))
 assert nodes[out][2]==I(i,Q(nz,i)) and not nodes[out][3];return out
@lru_cache(None)
def required(n):
 kind,a,form,hyps=nodes[n];assert not hyps
 if kind=='CALL':
  sc=schemas[a[0]];pairs=tuple(zip(sc['parameters'],a[1]));assert not sc['guards']
  return frozenset(tuple(sorted((inst(x,pairs),inst(y,pairs)))) for x,y in sc.get('disequalities',[]))
 if kind=='MP':return required(a[0])|required(a[1])
 if kind=='GEN':return required(a[1])
 assert kind in ('H1','H2','H3','H4','H5','H6','SYM');return frozenset()
def intro(a,b):
 hh=hyp(I(nodes[a][2],N(nodes[b][2])))
 return abstract(hh,mp(mp(hh,a),b))
def right(a):return dne(neg_imp_right(a))
def lift_allD(x,p):
 a,b=terms[nodes[p][2]][1:];hh=hyp(I(Dom(x),a));hd=hyp(Dom(x))
 local=abstract(hh,abstract(hd,mp(p,mp(hh,hd))))
 hq=hyp(allD(x,a));return abstract(hq,forall_mp(x,hq,gen(x,local)))
def exists_intro_at(Ax,x,y):
 Ay=subst(Ax,x,y);rev=transport(Ax,x,y)[1];edge=E(num(y),num(x))
 swapped=mp(call('exchange',edge,Ay,Ax),rev)
 mapper=apps(call('conditionalExistentialMapWithVacuity',num(x),Ay,edge,Ax),gen(num(x),swapped),vac(Ay,x))
 hy=hyp(Ay);out=abstract(hy,apps(mapper,hy,ax('H5',num(x),num(y))))
 assert nodes[out][2]==I(Ay,EX(num(x),Ax));return out
empty,rs,cs,rt,ct=map(num,(3,40,41,42,43))
def Union(t):return allD(u,allD(v,iff(App(t,u,v),I(N(App(empty,u,v)),App(rs,u,v)))))
NA=allD(u,allD(v,N(App(empty,u,v))))
# Exact self-union identity, derived under the explicit empty-edge premise.
a=App(rs,u,v);b=App(empty,u,v);hn=hyp(N(b));ha=hyp(a)
fwd=abstract(ha,mp(call('k',a,N(b)),ha));hor=hyp(I(N(b),a));rev=abstract(hor,mp(hor,hn))
point=abstract(hn,intro(fwd,rev));selfunion=lift_allD(u,lift_allD(v,point))
assert nodes[selfunion][2]==I(NA,Union(rs))
C=AND(Dom(rs),AND(Dom(cs),AND(Well(rs,cs),P(rs))))
B43=AND(Dom(ct),AND(Well(rs,ct),AND(P(rs),Union(rs))))
B41=AND(Dom(cs),AND(Well(rs,cs),AND(P(rs),Union(rs))))
assert subst(B43,43,41)==B41
support_intro=exists_intro_at(B43,43,41)
A42=AND(Dom(rt),EX(ct,AND(Dom(ct),AND(Well(rt,ct),AND(P(rt),Union(rt))))))
A40=AND(Dom(rs),EX(ct,B43));assert subst(A42,42,40)==A40
row_intro=exists_intro_at(A42,42,40)
hn=hyp(NA);hc=hyp(C);dc=neg_imp_left(right(hc));wc=neg_imp_left(right(right(hc)));pc=right(right(right(hc)))
b41=intro(dc,intro(wc,intro(pc,mp(selfunion,hn))))
a40=intro(neg_imp_left(hc),mp(support_intro,b41))
final=abstract(hn,abstract(hc,mp(row_intro,a40)))
assert nodes[final][2]==I(NA,I(C,EX(rt,A42)))
new=export('emptyUnionHasPTypedWitnessFixed',(),final,diseq=[list(x) for x in sorted(required(final))])
assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in new['disequalities'])
assert fv(new['output'])=={1,3,40,41}
cert=dict(base);cert.update(format='native-empty-union-p-typed-witness-v1',templates=templates+[new],roots=[new['name']],parent_certificate_sha256=BP,
 p_definition_source_sha256=PP,definitions={'P0_bound11':p0,'P_source40':P(rs),'P_witness42':P(rt),'NoApp_empty3':NA,'TypedSource':C,'Union_self':Union(rs),'Union_witness':Union(rt),'WitnessBody':A42},
 labels={'domain_parameter':1,'domain_binder':2,'empty_row':3,'source_row':40,'source_support':41,'witness_row':42,'witness_support':43},
 meaning='NoApp3 -> (D40 AND D41 AND Well40,41 AND P40) -> Ex42(D42 AND Ex43(D43 AND Well42,43 AND P42 AND Union(3,40,42))).')
# Keep literal parent proof rows, then prune only unused templates, not terms.
byname={s['name']:s for s in cert['templates']};needed=set()
def visit(n):
 if n in needed:return
 needed.add(n)
 for rr in byname[n]['proof']:
  if rr['rule']=='CALL':visit(rr['args'][0])
visit(new['name']);cert['retained_template_indices']=[i for i,s in enumerate(cert['templates']) if s['name'] in needed]
cert['templates']=[s for s in cert['templates'] if s['name'] in needed]
reader=H/'review_native_r00_erasure.py';prefix=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 prefix.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=prefix,type_ignores=[]),str(reader),'exec'),env)
replay=env['ns']['replay'];done,sizes,depths,counts=replay(cert)
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<1048576,('file cap',len(raw))
out=H/'native-empty-union-p-witness-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'SOURCE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),
 'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'base_sha256':BP,'p_definition_sha256':PP,'templates':len(cert['templates']),'term_nodes':len(terms),'builder_nodes':len(nodes),
 'root_rows':len(new['proof']),'root_tree_nodes':sizes[new['name']],'root_tree_depth':depths[new['name']],'root_guard_count':len(new['disequalities']),'free_labels':sorted(fv(new['output'])),
 'scope':'Actual existential row/support with Well and exact P, conditional on NoApp3 and a typed arbitrary P source relation. No full closed U sentence or arithmetic EqD/Z2 claimed.'}
out=H/'native-empty-union-p-witness-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
