"""Construct one exact expanded empty-relation extensional equality theorem.
Small symbolic DAG only; no flat proof or numeric formula expansion.
"""
from pathlib import Path
from datetime import datetime, timezone
from functools import lru_cache
from collections import Counter
import ast, copy, hashlib, json
H = Path(__file__).resolve().parent
ROOT = H.parents[2]
M = ROOT / 'lanes/logical-basis/bb195-metatheory'
PARENT = 'abbc0db5586b933b23d1b152f59800dec8d35baa8a1c7ba9749fcd3c16c0af1b'
p = M / 'native-empty-supported-row-certificate.json'
assert hashlib.sha256(p.read_bytes()).hexdigest() == PARENT
base = json.loads(p.read_text())
original = copy.deepcopy(base)
terms = base['terms']; ix = {tuple(t): i for i,t in enumerate(terms)}
schemas = {s['name']:s for s in base['templates']}
nodes=[]; ni={}; hypid=0
builder = M / 'native-atom-alpha.py'
assert hashlib.sha256(builder.read_bytes()).hexdigest() == '903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
body = [s for s in ast.parse(builder.read_text()).body if isinstance(s, ast.FunctionDef)]
exec(compile(ast.Module(body=body,type_ignores=[]),str(builder),'exec'))
F=T('NUM',1); ZERO=T('NUM',0)
num=lambda n:T('NUM',n)
d,w,r,s,p,u,v,ps,pt,k,q=[num(n) for n in (1,2,3,11,5,6,7,8,9,10,100)]
def iff(A,B): return AND(I(A,B),I(B,A))
def disj(A,B): return I(N(A),B)
def D(x): return Q(w,I(R(d,w),R(x,w)))
def allD(x,A): return Q(x,I(D(x),A))
def exD(x,A): return EX(x,AND(D(x),A))
def Nb(x,y): return AND(Q(q,iff(R(x,q),R(y,q))),Q(q,iff(R(q,x),R(q,y))))
def Sing(x,z): return allD(k,iff(R(z,k),Nb(k,x)))
def Dbl(x,y,z): return allD(k,iff(R(z,k),disj(Nb(k,x),Nb(k,y))))
Pair=exD(ps,exD(pt,AND(Sing(u,ps),AND(Dbl(u,v,pt),Dbl(ps,pt,p)))))
def App(row): return exD(p,AND(R(row,p),Pair))
A=App(r); B=App(s)
NA=allD(u,allD(v,N(A))); NB=allD(u,allD(v,N(B)))
EQ=allD(u,allD(v,iff(A,B)))
assert Pair==base['definitions']['Pair_uvp']
assert A==base['definitions']['App_ruv']
assert NA==base['definitions']['NoApp']
def intro(a,b):
 h=hyp(I(nodes[a][2],N(nodes[b][2])))
 return abstract(h,mp(mp(h,a),b))
ha=hyp(N(A)); hb=hyp(N(B)); aa=hyp(A); bb=hyp(B)
ab=abstract(aa,explode(mp(ha,aa),B))
ba=abstract(bb,explode(mp(hb,bb),A))
local=abstract(ha,abstract(hb,intro(ab,ba)))
assert nodes[local][2]==I(N(A),I(N(B),iff(A,B)))
def allD_two(x,X,Y,Z,closed):
 assert nodes[closed][2]==I(X,I(Y,Z)) and not nodes[closed][3]
 hx=hyp(I(D(x),X)); hy=hyp(I(D(x),Y)); hd=hyp(D(x))
 point=mp(mp(closed,mp(hx,hd)),mp(hy,hd))
 propositional=abstract(hx,abstract(hy,abstract(hd,point)))
 expected=I(I(D(x),X),I(I(D(x),Y),I(D(x),Z)))
 assert nodes[propositional][2]==expected and not nodes[propositional][3]
 universal=gen(x,propositional)
 qx=hyp(allD(x,X)); qy=hyp(allD(x,Y))
 qout=forall_mp(x,qy,forall_mp(x,qx,universal))
 result=abstract(qx,abstract(qy,qout))
 assert nodes[result][2]==I(allD(x,X),I(allD(x,Y),allD(x,Z)))
 return result
inner=allD_two(v,N(A),N(B),iff(A,B),local)
proof=allD_two(u,allD(v,N(A)),allD(v,N(B)),allD(v,iff(A,B)),inner)
assert nodes[proof][2]==I(NA,I(NB,EQ))
new=export('emptyApplicationsGiveRelationEqualityFixed',(),proof)
assert new['guards']==new['disequalities']==[]
cert=dict(base)
cert.update(format='native-empty-relation-equality-v1',templates=base['templates']+[new],
 roots=[new['name']],parent_certificate_sha256=PARENT,
 definitions=dict(base['definitions'],App_suv=B,NoApp_s=NB,EqRel_rs=EQ),
 labels=dict(base['labels'],other_row=11),
 meaning='Fully expanded NoApp_D(row3) -> NoApp_D(row11) -> EqRel_D(row3,row11); EqRel is binary extension equality, not arithmetic EqD.')
assert cert['templates'][:len(original['templates'])]==original['templates']
assert cert['terms'][:len(original['terms'])]==original['terms']
reader=H/'review_native_r00_erasure.py'; prefix=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple): break
 prefix.append(st)
env={'__file__':str(reader)}
exec(compile(ast.Module(body=prefix,type_ignores=[]),str(reader),'exec'),env)
replay=env['ns']['replay']
proved,sizes,depths,counts=replay(cert)
assert proved[new['name']]['output']==I(NA,I(NB,EQ))
negative=[]
for mode in ('missing_first_premise','wrong_row_extension','wrong_outer_binder','wrong_inner_binder','future_MP','unlicensed_HYP'):
 bad=copy.deepcopy(cert); last=bad['templates'][-1]
 if mode=='missing_first_premise': last['output']=I(NB,EQ)
 elif mode=='wrong_row_extension': last['output']=I(NA,I(NB,allD(u,allD(v,iff(A,A)))))
 elif mode in ('wrong_outer_binder','wrong_inner_binder'):
  gs=[r0 for r0 in last['proof'] if r0['rule']=='GEN']
  assert len(gs)==2
  target=next(r0 for r0 in gs if r0['args'][0]==(u if mode=='wrong_outer_binder' else v))
  target['args'][0]=p
 elif mode=='future_MP':
  j=next(i for i,r0 in enumerate(last['proof']) if r0['rule']=='MP')
  last['proof'][j]['args'][0]=j
 else: last['proof'][0]['rule']='HYP'
 try: replay(bad)
 except (AssertionError,KeyError,IndexError,ValueError): negative.append(mode)
 else: raise AssertionError(('accepted invalid proof',mode))
# The negative controls can intern a diagnostic expected term. Truncate those
# unused term-pool suffixes before producing the source-bound artifact.
reachable_term_count=max(max(r0['formula'] for r0 in new['proof']),new['output'])+1
# Preserve all parent terms and all actual proof terms, including terms used in
# CALL arguments which can lie after a formula ID.
used=set()
def walk_term(i):
 if i in used:return
 used.add(i); z=terms[i]
 if z[0] in ('I','Q','R','E'):walk_term(z[1]);walk_term(z[2])
for r0 in new['proof']:
 walk_term(r0['formula'])
 if r0['rule']=='CALL':
  for i in r0['args'][1]:walk_term(i)
 elif r0['rule']=='GEN':walk_term(r0['args'][0])
 elif r0['rule'] not in ('MP','CODE_ALIAS_R00'):
  for i in r0['args']:
   if type(i) is int:walk_term(i)
for i in cert['definitions'].values():walk_term(i)
keep=max(len(original['terms']),max(used)+1)
cert['terms']=terms[:keep]
replay(cert)
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode()
assert len(raw)<1048576
out=H/'native-empty-relation-equality-certificate.json'; assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'SOURCE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW',
 'parent_sha256':PARENT,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),
 'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'templates':len(cert['templates']),'new_template_rows':len(new['proof']),'new_rules':dict(Counter(r0['rule'] for r0 in new['proof'])),
 'primitive_tree_nodes':sizes[new['name']],'tree_depth':depths[new['name']],
 'definition_identity_with_parent':['Pair_uvp','App_ruv','NoApp'],
 'empty_parameters_and_guards':True,'negative_controls':negative,
 'scope':'A fixed fully expanded EqRel consequence. No arithmetic EqD/Z2, no full-Q graph completion, no numeric emission or kernel theorem.'}
pout=H/'native-empty-relation-equality-check.json';assert not pout.exists();pout.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
