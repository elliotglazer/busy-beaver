"""Standalone Gamma10 source/native/consumption audit. No producer/helper imports."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory'
OUT=HERE/'independent-review.json';assert not OUT.exists()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
SOURCE={
'canonical':(K/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'),
'whole_u':(E/'native-canonical-u-existsupport4097-to32-linked-certificate.json','ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7'),
'fields':(E/'native-canonical-u-four-domain-arrows-certificate.json','d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148'),
'intake':(E/'canonical-input-p-p0-source-intake.json','a0e3fad7dd2ec7f5bff5d6b370597bc290d7f5eb5609fcbf691d147ebe01107d'),
'checker':(M/'check-native-library-q218.py','b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'),
'native_reader':(E/'review_native_implication_transport.py','e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'),
'native_base':(M/'native-r-only-library-q218.json','3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'),
'source_audit':(K/'q218-logical-delta-audit.json','a2583eccf6b374f3a90bdde22216e2d537fa88e3efe3bd3b72fb30829b8fcc29'),
'grammar':(K/'expand_supported_definition_block_v1.py','f89cc489e62d94443b1608da5dcb26dc5917a6b9ac008a9cfa018da2434ed51b'),
'comprehension':(W/'lanes/equality-seed/full-q/concrete-interpretation/finite-comprehension-list.txt','3782eb6fa0d7e0ec0e5dd0228e0bba1a9cb1cc980dd52c7c78ba743f4161f528')}
def load(path,pin):
 raw=path.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
 c=json.loads(raw);assert len(c.get('terms',[]))<50000;return c
for path,pin in SOURCE.values():assert path.stat().st_size<3*1048576 and sha(path)==pin
src={k:load(*SOURCE[k])for k in ['canonical','whole_u','fields','intake']}
ts=[];pool={}
def mk(*t):
 if t not in pool:
  pool[t]=len(ts);ts.append(t) # cap is per serialized artifact, not shared audit interning
 return pool[t]
def N(n):return mk('NUM',n)
F=N(1)
def I(a,b):return mk('I',a,b)
def Q(v,a):return mk('Q',N(v),a)
def R(a,b):return mk('R',N(a),N(b))
def neg(a):return I(a,F)
def AND(a,b):return neg(I(a,neg(b)))
def OR(a,b):return I(neg(a),b)
def IFF(a,b):return AND(I(a,b),I(b,a))
def EX(v,b):return neg(Q(v,neg(b)))
def unpack(j,tag='I'):
 t=ts[j];assert t[0]==tag;return t[1:]
def both(j):
 a,f=unpack(j);assert f==F;a,b=unpack(a);b,f=unpack(b);assert f==F;return a,b
def qbody(j):
 v,b=unpack(j,'Q');assert ts[v][0]=='NUM';return ts[v][1],b
def all_d(j,v):
 z,b=qbody(j);assert z==v;return unpack(b)
def exbody(j,v):
 q,f=unpack(j);assert f==F;z,b=qbody(q);assert z==v;b,f=unpack(b);assert f==F;return b
def load_dag(c):
 out=[]
 for j,t in enumerate(c['terms']):
  assert t[0]in('NUM','VAR','I','Q','R','E')
  if t[0]in('NUM','VAR'):out.append(mk(*t))
  else:
   assert len(t)==3 and all(type(x)is int and 0<=x<j for x in t[1:]);out.append(mk(t[0],out[t[1]],out[t[2]]))
 return out
maps={k:load_dag(c)for k,c in src.items()}
def at(k,j):return maps[k][j]
@lru_cache(None)
def free(j):
 t=ts[j]
 if t[0]=='NUM':assert j==F;return frozenset()
 if t[0]in('R','E'):return frozenset(ts[v][1]for v in t[1:])
 if t[0]=='I':return free(t[1])|free(t[2])
 assert t[0]=='Q';return free(t[2])-{ts[t[1]][1]}
@lru_cache(None)
def labels(j):
 t=ts[j]
 if t[0]=='NUM':return frozenset()
 if t[0]in('R','E'):return frozenset(ts[v][1]for v in t[1:])
 if t[0]=='I':return labels(t[1])|labels(t[2])
 return labels(t[2])|{ts[t[1]][1]}
captures=[]
@lru_cache(None)
def sub(j,a,b):
 if a==b or a not in free(j):return j
 t=ts[j]
 if t[0]in('R','E'):return mk(t[0],*[N(b if ts[v][1]==a else ts[v][1])for v in t[1:]])
 if t[0]=='I':return I(sub(t[1],a,b),sub(t[2],a,b))
 assert t[0]=='Q';v=ts[t[1]][1];body=t[2];assert v!=a
 if v==b:
  z=max(labels(body)|{a,b})+1;captures.append([a,b,v,z]);body=sub(body,v,z);v=z
 return Q(v,sub(body,a,b))
def clauses(j):
 out=[]
 for _ in range(10):a,j=both(j);out.append(a)
 return out+[j]
def fields(j):
 dr,j=all_d(j,29);ds,j=all_d(j,30);ws,j=unpack(j);ps,j=unpack(j)
 dt,j=both(exbody(j,31));du,j=both(exbody(j,32));wt,j=both(j);pt,union=both(j)
 return[dr,ds,ws,ps,dt,du,wt,pt,union]
def pparts(j):
 a,_=qbody(j);da,j=all_d(j,a);b,_=qbody(j);db,j=all_d(j,b);well,j=unpack(j);ss,p0=unpack(j);return(a,b,da,db,well,ss,p0)
old=at('whole_u',src['whole_u']['definitions']['OutputWholeU']);new=at('canonical',9325)
j=at('canonical',9457)
for side in src['intake']['source_path']['to_literal_U9325_ast_child_path']:
 assert side in(1,2)and ts[j][0]in('I','Q');j=ts[j][side]
assert j==new
of,nf=fields(old),fields(new)
assert of==[at('fields',x)for x in src['fields']['definitions']['old_fields']]
assert nf==[at('canonical',x)for x in[723,728,3209,8084,1006,1011,4246,9292,9301]]
cp,tp=pparts(nf[3]),pparts(of[3]);assert cp[:2]==(31,32)and tp[:2]==(26,27)
assert cp[-1]==at('canonical',8078)and tp[-1]==at('fields',1836)
common=sub(cp[-1],31,26);assert sub(common,32,27)==common
G0=clauses(common)[10];ULT=clauses(tp[-1])[10]
assert G0==sub(at('canonical',8048),31,26)and ULT==at('fields',1806)
def align_pair(j,x,y,a,b):
 v,z=qbody(j);assert v==x;d,z=unpack(sub(z,x,a));v,z=qbody(z);assert v==y;return Q(a,I(d,Q(b,sub(z,y,b))))
G1=align_pair(G0,33,34,28,29)
d28,j=all_d(G1,28);d29,j=all_d(j,29);WA0,S0=unpack(j)
S1=align_pair(S0,35,36,30,31)
d30,j=all_d(S1,30);d31,j=all_d(j,31);WB0,C0=unpack(j)
e28,j=all_d(ULT,28);e29,j=all_d(j,29);WA1,S3=unpack(j)
e30,j=all_d(S3,30);e31,j=all_d(j,31);WB1,C3=unpack(j)
dr,j=both(sub(exbody(C0,37),37,32));C1=EX(32,AND(dr,EX(33,sub(exbody(j,38),38,33))))
dr,j=both(exbody(C1,32));ds,wf0=both(exbody(j,33));W0,F0=both(wf0)
er,j=both(exbody(C3,32));es,wf1=both(exbody(j,33));W1,F1=both(wf1)
C2=EX(32,AND(er,EX(33,AND(es,wf0))))
def domain(v,k):assert k not in(1,v);return Q(k,I(R(1,k),R(v,k)))
assert[d28,d29,d30,d31,e28,e29,e30,e31,dr,ds,er,es]==[domain(*x)for x in[(28,34),(29,35),(30,36),(31,37),(28,29),(29,30),(30,31),(31,32),(32,38),(33,39),(32,33),(33,34)]]
assert free(G0)==free(ULT)=={1,26}
assert free(WA0)==free(WA1)=={1,28,29}and free(WB0)==free(WB1)=={1,30,31}
assert all(free(j)=={1,26,28,30}for j in[C0,C1,C2,C3])
assert free(F0)==free(F1)=={1,26,28,30,32}
# Independently reconstruct the full supported-relation grammar. All ordinary
# bound roles follow the source's active-depth allocator; Nb reserves 4096.
def AD(v,b):return Q(v,I(domain(v,v+1),b))
def ED(v,b):return EX(v,AND(domain(v,v+1),b))
def nb(x,y):return AND(Q(4096,IFF(R(x,4096),R(y,4096))),Q(4096,IFF(R(4096,x),R(4096,y))))
def sing(x,s,k):return AD(k,IFF(R(s,k),nb(k,x)))
def dbl(x,y,t,k):return AD(k,IFF(R(t,k),OR(nb(k,x),nb(k,y))))
def app(row,x,y,p):
 assert len({p,p+1,p+2,p+3})==4 and not({p,p+1,p+2,p+3,p+4,4096}&{row,x,y,1})
 s,t,k=p+1,p+2,p+3
 pair=ED(s,ED(t,AND(sing(x,s,k),AND(dbl(x,y,t,k),dbl(s,t,p,k)))))
 return ED(p,AND(R(row,p),pair))
def well(row,supp,p):
 x,y=p+1,p+2
 # Pair's two witnesses start after the three Well quantifiers.
 s,t,k=p+3,p+4,p+5
 pair=ED(s,ED(t,AND(sing(x,s,k),AND(dbl(x,y,t,k),dbl(s,t,p,k)))))
 return AD(p,AD(x,AD(y,I(AND(R(row,p),pair),AND(R(supp,x),R(supp,y))))))
# Recover actual Well binder starts rather than assuming they shifted uniformly.
for term,row,supp in[(WA0,28,29),(WA1,28,29),(WB0,30,31),(WB1,30,31),(W0,32,33),(W1,32,33)]:
 p,_=qbody(term);assert term==well(row,supp,p)
def matrix(f,x,y):
 dx,j=all_d(f,x);dy,b=all_d(j,y);lr,rl=both(b);out,rhs=unpack(lr);rhs2,out2=unpack(rl);assert(out,rhs)==(out2,rhs2)
 source,tail=both(rhs);n,e=both(tail)
 q,falsity=unpack(e);assert falsity==F;z,_=qbody(q);dz,body=both(exbody(e,z));a,edge=both(body)
 assert n==nb(x,y)and dz==domain(z,z+1)
 assert out==app(32,x,y,y+1)and source==app(26,x,y,y+1)
 assert a==app(28,x,z,z+1)and edge==app(30,x,z,z+1)
 return dx,dy,b,out,source,tail,n,e
for f,x,y in[(F0,39,40),(F1,34,35)]:
 dx,dy,*_=matrix(f,x,y);assert(dx,dy)==(domain(x,x+1),domain(y,y+1))
Fa=align_pair(F0,39,40,34,35)
# Member alignment deliberately retains the old bound domain-probe labels.
fd34,j=all_d(Fa,34);fd35,B0=all_d(j,35)
fe34,j=all_d(F1,34);fe35,B1=all_d(j,35)
assert(fd34,fd35,fe34,fe35)==(domain(34,40),domain(35,41),domain(34,35),domain(35,36))
lr,rl=both(B0);AO0,rhs=unpack(lr);assert unpack(rl)==(rhs,AO0);AS0,RH0=both(rhs);NB0,EX0=both(RH0)
lr,rl=both(B1);AO1,rhs=unpack(lr);assert unpack(rl)==(rhs,AO1);AS1,RH1=both(rhs);NB1,EX1=both(RH1)
assert NB0==NB1==nb(34,35)
assert AO0==app(32,34,35,41)and AO1==app(32,34,35,36)
assert AS0==app(26,34,35,41)and AS1==app(26,34,35,36)
assert EX0==ED(41,AND(app(28,34,41,42),app(30,34,41,42)))
assert EX1==ED(36,AND(app(28,34,36,37),app(30,34,36,37)))
# RH metadata denotes the complete right-hand side, including source App.
RH0=AND(AS0,RH0);RH1=AND(AS1,RH1)
keys='G0 G1 ULT S0 S1 S3 WA0 WA1 WB0 WB1 C0 C1 C2 C3 W0 W1 F0 F1 wf0 wf1 d28 d29 d30 d31 e28 e29 e30 e31 dr ds er es Fa fd34 fd35 fe34 fe35 B0 B1 AO0 AO1 AS0 AS1 RH0 RH1 NB0 NB1 EX0 EX1'.split()
DEFS={k:globals()[k]for k in keys}
CERT=W/'lanes/integration/q-gamma10-complete/native-gamma10-complete-linked-certificate.json'
CERTPIN='d5bda2c7003ab42aa689d1c30fe94e3e0b7d528ee8b54bc746b8010dc0a2fd6a'
c=load(CERT,CERTPIN)
expected_pins={'outer':'9919d56d8eb7f09f1de585e7e5850cbb81373e28fff5fa4fea772f03a8ea563b','second':'6d170c596b97372386707ce6398921475e12a8f1ae213853c687c0042bc11c29','witness':'4e6d786fb24df8865575e6906c677472586a439fe1d0518234e69f656dd108e2','member':'5aac4c994d06fb7828761afab5d6bee06886695739ac0f9dd1c353c27d561407','out_forward':'69bc35d069faad70e0098c4ceba01a26bba50e83f3505a20e8bae52cd88e9b60','out_reverse':'a5eaadc75df3f36f75bc033fe843ff788a8c96884a040b4b953e4f96e9294d14','source_forward':'fe463734bbabdd3095e13d7d14908d5e8584b622496b4c82c4eb5a0cf8d2f6c8','source_reverse':'de9d55042acbde0f00352866084cdf7a2d3d34814cef3671f08d6bb88489155e','exists_forward':'99752723759fde7b191257df2701855b17c5c5293c19a7767d0fc2a5f2f90dc1','exists_reverse':'87b56154a909ef3d386a881aa00f472da39996ed6ea6c5b93654be611caec570','second_well':'065db483424f0429429b064492e6bf85256c0c898cfead71dbe12d1a1899bd78','output_well':'e6325ebd26047f79c88d5fc886314a6e3c0ac9033fe7b0f5cc3aeb1b8301ffff','first_well':'3a4b63abe90d905b1e22065bd956d9ad968142dd45959f5b1f9e178ec386a375','domain':'c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089','ops':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}
assert c['parent_pins']==expected_pins
fresh=['outer','second','witness','member','exists_forward','exists_reverse']
reviewer_authored_gamma8=['out_forward','out_reverse','source_forward','source_reverse']
expected_files={k:'lanes/integration/q-gamma10-complete/native-gamma10-'+k+'-certificate.json' for k in fresh}
expected_files.update({k:'lanes/integration/q-gamma8-complete/native-gamma8-'+k+'-certificate.json' for k in reviewer_authored_gamma8})
expected_files.update({k:'lanes/integration/q-gamma2-complete/native-gamma2-'+k+'-certificate.json' for k in ['second_well','output_well']})
expected_files.update(first_well='lanes/equality-seed/full-q-n-calculus/native-canonical-u-input-p-gamma01-parameter-well-certificate.json',domain='lanes/q-machine/viable-alternative/native-domain-probe-schema-certificate.json',ops='lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json')
assert c['parent_files']==expected_files
assert len(c['proof'])==315 and len(c['terms'])==2068
P={};parent_inputs={}
for key,pin in expected_pins.items():
 p=(W/c['parent_files'][key]).resolve();assert p.is_relative_to(W.resolve());P[key]=load(p,pin)
 parent_inputs[key]={'path':c['parent_files'][key],'sha256':pin,'bytes':p.stat().st_size,'terms':len(P[key]['terms'])}
for k,p in P.items():
 assert p['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 if k not in('domain','ops'):
  assert len(p['templates'])==98 and p['templates'][:97]==P['ops']['templates']and p['terms'][:len(P['ops']['terms'])]==P['ops']['terms']
# Only the independently authored finite native checker is loaded as executable input.
checker=SOURCE['checker'][0];body=[]
for st in ast.parse(checker.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(checker)};exec(compile(ast.Module(body=body,type_ignores=[]),str(checker),'exec'),env);replay=env['ns']['replay']
proved={};metrics={}
for k,p in P.items():
 tick=time.monotonic();done,sz,dp,ct=replay(p);assert not ct.get('CODE_ALIAS_R00',0);proved[k]=done
 metrics[k]={'templates':len(done),'seconds':time.monotonic()-tick,'counts':dict(ct)}
 assert time.monotonic()-START<18
NAMES={k:p['roots'][0]for k,p in P.items()if k not in('domain','ops')}
ALLOWED={k:{v}for k,v in NAMES.items()};ALLOWED.update(domain={'domainFreshToProbe2','domainProbe2ToFresh'},ops={'composition','k','nativeS','distribution'})
guard_checks=0
@lru_cache(None)
def instantiate(key,name,args):
 global guard_checks
 assert name in ALLOWED[key];p=P[key];s=proved[key][name];assert not s['guards']and len(args)==len(s['parameters'])
 mapping=dict(zip(s['parameters'],args))
 @lru_cache(None)
 def go(j):
  if j in mapping:return mapping[j]
  t=p['terms'][j];assert t[0]in('NUM','I','Q','R','E');return mk(*t)if t[0]=='NUM'else mk(t[0],go(t[1]),go(t[2]))
 for a,b in s['disequalities']:
  aa,bb=ts[go(a)],ts[go(b)];assert aa[0]==bb[0]=='NUM'and aa[1]!=bb[1];guard_checks+=1
 return go(s['output'])
expected={'outer':I(G0,G1),'second':I(S0,S1),'witness':I(C0,C1),'member':I(F0,Fa),'out_forward':I(AO0,AO1),'out_reverse':I(AO1,AO0),'source_forward':I(AS0,AS1),'source_reverse':I(AS1,AS0),'exists_forward':I(EX0,EX1),'exists_reverse':I(EX1,EX0),'second_well':I(WB1,WB0),'output_well':I(W0,W1),'first_well':I(WA1,WA0)}
for k,v in expected.items():assert instantiate(k,NAMES[k],())==v,(k,'exact export mismatch')
for k in fresh:
 p=P[k];pm=load_dag(p)
 want={key:DEFS[key] for key in keys[:32]} if k in ['outer','second','witness'] else DEFS
 assert {key:pm[j] for key,j in p['definitions'].items()}==want,(k,'definition mismatch')
 assert p['canonical_X0_pin']==SOURCE['canonical'][1]
 assert p['source_U_pin']==SOURCE['whole_u'][1] and p['field_intake_pin']==SOURCE['fields'][1]
 assert p['roots']==['canonicalInputPGamma10_'+k]

positions={'clause_index':10,'original_gamma10':8048,'target_gamma10':1806,'original_p0':8078,'target_p0':1836,'whole_p0_substitution':[31,26]}
sourcepins={a:SOURCE[b][1]for a,b in[('canonical_X0','canonical'),('intermediate_U','whole_u'),('field_intake','fields')]}
def verify(q):
 assert q['format']=='complete-canonical-input-p-gamma10-linked-v1'and q['export']=='canonicalInputPGamma10ToIntermediate'
 assert q['parent_pins']==expected_pins and q['parent_files']==c['parent_files']
 assert q['source_positions']==positions and q['source_pins']==sourcepins
 assert len(q['terms'])<50000 and len(q['proof'])==315
 assert len({tuple(t) for t in q['terms']})==len(q['terms'])
 for t in q['terms']:
  if t[0]=='NUM':assert len(t)==2 and type(t[1]) is int and t[1]>=0
 cm=load_dag(q);assert not any(t[0]=='VAR'for t in q['terms'])
 assert{k:cm[j]for k,j in q['definitions'].items()}==DEFS
 results=[];deps=[];calls={};gens=[]
 for j,r in enumerate(q['proof']):
  rule,args=r['rule'],r['args']
  if rule=='CALL':
   assert all(type(a) is int and 0<=a<len(cm) for a in args)
   v=instantiate(r['parent'],r['export'],tuple(cm[a]for a in args));deps.append([]);calls[j]=(r['parent'],r['export'])
  elif rule=='MP':
   assert len(args)==2 and all(type(a)is int and 0<=a<j for a in args)
   a,v=unpack(results[args[0]]);assert a==results[args[1]];deps.append(args)
  else:
   assert rule=='GEN'and len(args)==2
   z,prior=args;assert type(z)is int and 0<=z<len(cm) and type(prior)is int and 0<=prior<j and ts[cm[z]][0]=='NUM'
   v=mk('Q',cm[z],results[prior]);deps.append([prior]);gens.append(ts[cm[z]][1])
  assert type(r['formula']) is int and 0<=r['formula']<len(cm)
  assert v==cm[r['formula']],(j,rule);results.append(v)
 assert q['endpoint']==len(results)-1 and results[-1]==cm[q['output']]==I(G0,ULT)
 reached=set();todo=[q['endpoint']]
 while todo:
  j=todo.pop()
  if j not in reached:reached.add(j);todo.extend(deps[j])
 assert reached==set(range(len(results)))
 used={calls[j]for j in reached if j in calls};assert{k for k,n in used}==set(P)
 return reached,used,gens
reached,used,gens=verify(c)
# Follow actual native endpoint dependencies, not just listed parent libraries.
native_reached=set();primitives=Counter();todo=[(k,n,proved[k][n]['endpoint'])for k,n in used]
while todo:
 k,n,j=todo.pop()
 if(k,n,j)in native_reached:continue
 native_reached.add((k,n,j));r=proved[k][n]['proof'][j];rule,args=r['rule'],r['args']
 if rule=='CALL':todo.append((k,args[0],proved[k][args[0]]['endpoint']))
 elif rule=='MP':todo.extend((k,n,a)for a in args)
 elif rule=='GEN':todo.append((k,n,args[1]))
 else:primitives[rule]+=1
assert set(primitives)<={'R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218'}
negative=[]
def reject_source(label,formula):
 try:matrix(formula,34,35)
 except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('source mutation accepted',label))
source_bad_diag=ED(36,AND(app(28,36,36,37),app(30,34,36,37)))
source_bad_edge=ED(36,AND(app(28,34,36,37),app(30,36,35,37)))
reject_source('source parser rejects Gamma9 diagonal',AD(34,AD(35,IFF(AO1,AND(AS1,AND(NB1,source_bad_diag))))))
reject_source('source parser rejects incorrect B edge',AD(34,AD(35,IFF(AO1,AND(AS1,AND(NB1,source_bad_edge))))))
reject_source('source parser rejects omitted Nb',AD(34,AD(35,IFF(AO1,AND(AS1,EX1)))))
def reject(label,edit):
 q=copy.deepcopy(c);edit(q)
 try:verify(q)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('invalid mutation accepted',label))
def put_formula(q,j):
 ix={tuple(t):i for i,t in enumerate(q['terms'])}
 @lru_cache(None)
 def go(a):
  t=ts[a];z=t if t[0]=='NUM'else(t[0],go(t[1]),go(t[2]))
  if z not in ix:ix[z]=len(q['terms']);q['terms'].append(list(z))
  return ix[z]
 return go(j)
def replace_def(q,name,j):q['definitions'][name]=put_formula(q,j)
reject('removed Nb conjunct',lambda q:replace_def(q,'RH1',AND(AS1,EX1)))
bad_diagonal=ED(36,AND(app(28,36,36,37),app(30,34,36,37)))
reject('Gamma9 diagonal A(z,z) substituted for A(x,z)',lambda q:replace_def(q,'EX1',bad_diagonal))
bad_edge=ED(36,AND(app(28,34,36,37),app(30,36,35,37)))
reject('B(z,y) substituted for B(x,z)',lambda q:replace_def(q,'EX1',bad_edge))
cap=EX(34,sub(exbody(EX1,36),36,34));assert free(cap)!=free(EX1)
reject('existential binder captures member x',lambda q:replace_def(q,'EX1',cap))
reject('independent parameter Wells confused',lambda q:q['definitions'].__setitem__('WB1',q['definitions']['WA1']))
reject('wrong source clause index',lambda q:q['source_positions'].__setitem__('clause_index',9))
reject('wrong canonical source pin',lambda q:q['source_pins'].__setitem__('canonical_X0','0'*64))
reject('forged parent hash',lambda q:q['parent_pins'].__setitem__('exists_forward','0'*64))
reject('unconditional target',lambda q:q.__setitem__('output',q['definitions']['ULT']))
reject('unpaid substitution',lambda q:q['proof'][0].__setitem__('rule','SUBST'))
mi=next(j for j,r in enumerate(c['proof'])if r['rule']=='MP');gi=next(j for j,r in enumerate(c['proof'])if r['rule']=='GEN')
reject('reversed MP premises',lambda q:q['proof'][mi]['args'].reverse())
reject('future MP premise',lambda q:q['proof'][mi]['args'].__setitem__(0,mi))
reject('future GEN premise',lambda q:q['proof'][gi]['args'].__setitem__(1,gi))
reject('forged first linked formula',lambda q:q['proof'][0].__setitem__('formula',q['definitions']['ULT']))
for k in ['exists_forward','exists_reverse']:
 bad=copy.deepcopy(P[k]);bad['templates'][-1]['disequalities'].pop(0)
 try:replay(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(k+' actual native guard removed')
 else:raise AssertionError('missing native guard accepted')
assert time.monotonic()-START<20
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_GAMMA10_SOURCE_NATIVE_CONSUMPTION_PASS','reviewer_sha256':sha(Path(__file__)),'reviewer_provenance':{'adapted_independent_checker':'lanes/integration/q-gamma8-independent-review/review_gamma8_v2.py','source_checker_sha256':'66bd6552bedbc8eaec0c5ffc96df4a05267e009bddf2531c4ed77585df1417bd','producer_helpers_imported':False},'independence_limit':'Reviewer is independent of Gamma10 producer q_gamma2_producer, but previously authored the four reused Gamma8 App parents. Root must perform its own subsequent independent replay. This is not root acceptance.','reviewer_authored_reused_parents':reviewer_authored_gamma8,'budget_accounting':{'prior_small_source_and_preparation_allowance_seconds':4.0,'aggregate_bounded_attempt_seconds':4.0+time.monotonic()-START,'limit_seconds':25.0},'certificate_sha256':CERTPIN,'source_inputs':{k:{'path':str(p.relative_to(W)),'sha256':h}for k,(p,h)in SOURCE.items()},'source_positions':positions,'source_path':'9457 -> 9325 -> inputP8084 -> P0_8078 -> whole S31to26 -> conjunct10; intermediate inputP -> P0_1836 -> literal1806','full_definitions_checked':keys,'full_filter':'App(source,x,y) AND (Nb(x,y) AND exists-domain z (App(A,x,z) AND App(B,x,z)))','same_output_witnesses':[32,33],'endpoint_free_labels':sorted(free(G0)),'capture_events_in_source_reconstruction':captures,'parents':parent_inputs,'native_replays':metrics,'instantiated_native_disequalities_checked':guard_checks,'linked_rows':len(c['proof']),'reachable_linked_rows':len(reached),'consumed_exports':sorted(used),'closed_GEN_labels':gens,'reachable_native_rows':len(native_reached),'reachable_native_primitives':dict(primitives),'negative_controls':negative,'certificate_bytes':CERT.stat().st_size,'certificate_terms':len(c['terms']),'working_terms':len(ts),'seconds':time.monotonic()-START,'scope':'Exact complete Gamma10 implication under pinned native Q218 rules. This is finite symbolic proof verification, without tree or numeral expansion. No whole P0/P/U/X0, intended-theory calibration, kernel or literal-machine theorem.'}
assert report['budget_accounting']['aggregate_bounded_attempt_seconds']<25
with OUT.open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({k:report[k]for k in['status','reviewer_sha256','certificate_sha256','linked_rows','reachable_linked_rows','reachable_native_rows','negative_controls','seconds','working_terms']},indent=2))
