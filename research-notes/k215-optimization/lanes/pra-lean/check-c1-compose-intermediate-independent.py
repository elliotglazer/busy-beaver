"""Independent exact-source/native audit of the two C1 intermediate children."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
START=time.monotonic()
HERE=Path(__file__).resolve().parent;W=HERE.parents[1]
H=W/'lanes/logical-basis/bb195-metatheory';K=W/'lanes/k-schema/viable-alternative'
SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
OP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'
PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
CP={'forward':'471ace682cd8fcbda202a3bbc27a349075b58f8abf38bf968c14aafb6ed8526f',
'reverse':'cf26f6a93c6d14c65b549a2038a40a0b72ad7f5fd3e04836ab186104dbbf0810'}
NOTES={'forward':'ec338958894ae86bff2b3af326080da542cc4365b5abd1aa1a8b7cade91829f7',
'reverse':'e496cad4bd460dec1456221cf7c6d8833fa38ff84645cb4ae9c754eec3970447'}
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==pin
 return json.loads(raw)
S=load(K/'x0-full-definition-block-v1.json',SP)
O=load(K/'native-c1-whole-witness-coordinate-certificate.json',OP)
P=load(K/'native-neighborhood-probe-change-certificate.json',PP)
C={s:load(K/('native-c1-compose-intermediate-'+s+'-certificate.json'),p)for s,p in CP.items()}
for s,p in NOTES.items():
 raw=(K/('native-c1-compose-intermediate-'+s+'-proof.txt')).read_bytes()
 assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==p
ct=[];pool={};bt=[];bp={}
SOURCE_READER='1f4a056f37a04ae485b5f02a4a3bcd77459b0b986d4fd060d6b20fdd9363a08d'
old_reader=H/'check-c1-compose-output-app-independent.py'
assert hashlib.sha256(old_reader.read_bytes()).hexdigest()==SOURCE_READER
u=H/'check-native-actual-c2-constant-edge-independent.py'
UP='b0628b645f966ba14a218e24766edd2e490e5dcb879f9b115598949196f07711'
assert hashlib.sha256(u.read_bytes()).hexdigest()==UP
names={'mk','canon','imp','conj','allguard','exists','bind','db','fv','bound'}
exec(compile(ast.Module(body=[n for n in ast.parse(u.read_text()).body if isinstance(n,ast.FunctionDef)and n.name in names],type_ignores=[]),str(u),'exec'))
num=lambda n:mk('NUM',n);F=num(1);i=lambda a,b:mk('I',a,b);q=lambda x,a:mk('Q',num(x),a);neg=lambda a:i(a,F);And=lambda a,b:neg(i(a,neg(b)));R=lambda x,y:mk('R',num(x),num(y))
sm=canon(S['terms']);om=canon(O['terms'])
# Recover actual Compose fields from the entire original witness/C1 output.
j=sm[S['roots']['X0Composition_X17']]
for row,sup,n in ((19,20,4),(21,22,4),(23,24,3),(25,26,3)):
 _,j=allguard(j,row);_,j=allguard(j,sup)
 for _ in range(n):_,j=imp(j)
_,output=imp(j);assert output==sm[9426]
d27,j=conj(exists(output,27));d28,j=conj(exists(j,28))
assert(d27,d28)==(sm[589],sm[594])
for expected in (2210,7079,9325):
 field,j=conj(j);assert field==sm[expected]
nfun,ncompose=conj(j);assert nfun==sm[9385] and ncompose==sm[9402]
os=next(s for s in O['templates']if s['name']=='c1Coordinates_emptySourceHasTypedUCompositionWitnessFixed')
premise,oldout=imp(om[os['output']])
assert premise==om[34377]
od27,j=conj(exists(oldout,27));oldbundle,graphs=conj(exists(j,28))
ofun,ocompose=conj(graphs)
assert ofun==om[34205] and ocompose==om[32530]
def compparts(j,x,y,z,h,f,g):
 dx,j=allguard(j,x);dy,matrix=allguard(j,y)
 fw,bw=conj(matrix);ah,ex=imp(fw);assert imp(bw)==(ex,ah)
 dz,pair=conj(exists(ex,z));af,ag=conj(pair)
 def app(k,row,args):
  nq,ff=imp(k);assert ff==F and ct[nq][0]=='Q'
  p=ct[ct[nq][1]][1];body,ff=imp(ct[nq][2]);assert ff==F
  domain,rest=conj(body);member,pp=conj(rest)
  assert member==R(row,p) and fv(domain)=={1,p} and fv(pp)=={1,p}|set(args)
  assert fv(k)=={1,row}|set(args)
  return p
 bh,bf,bg=app(ah,h,(x,y)),app(af,f,(x,z)),app(ag,g,(z,y))
 assert fv(dx)=={1,x} and fv(dy)=={1,y} and fv(dz)=={1,z}
 return {'AppH':ah,'AppF':af,'AppG':ag,'MidDomain':dz,
 'OuterDomains':[dx,dy],'Intermediate':ex,'Matrix':matrix,'PairBinders':[bh,bf,bg]}
a=compparts(ocompose,6,7,33,27,23,25)
b=compparts(ncompose,29,30,31,27,23,25)
for k,oi,ni in [('AppH',6569,2277),('AppF',30891,2933),('AppG',32512,2770),
 ('MidDomain',30840,1006),('Intermediate',32521,9393)]:
 assert a[k]==om[oi] and b[k]==sm[ni]
assert a['OuterDomains']==[om[6392],om[6395]] and b['OuterDomains']==[sm[723],sm[728]]
assert a['PairBinders']==[5,5,5] and b['PairBinders']==[31,32,32]
# Lexical simultaneous free-coordinate map; it never renames bound occurrences.
@lru_cache(None)
def lex(j,pairs,env=()):
 t=ct[j];mapping=dict(pairs)
 if t[0]=='NUM':assert t[1]==1;return j
 if t[0]=='R':
  return mk('R',*[num(mapping.get(ct[v][1],ct[v][1]))if ct[v][1]not in env else v for v in t[1:]])
 if t[0]=='I':return i(lex(t[1],pairs,env),lex(t[2],pairs,env))
 assert t[0]=='Q';x=ct[t[1]][1]
 # If a target binder is present, reject capture of every renamed free source.
 assert all(x!=v or u in env or u not in fv(t[2])for u,v in pairs)
 return q(x,lex(t[2],pairs,env+(x,)))
OLD=a['Intermediate'];A=lex(OLD,((6,29),(7,30)));B=b['Intermediate']
assert not({29,30}&bound(OLD)) and fv(OLD)=={1,6,7,23,25}
assert fv(A)==fv(B)=={1,23,25,29,30}
assert A==neg(q(33,neg(And(a['MidDomain'],And(lex(a['AppF'],((6,29),(7,30))),lex(a['AppG'],((6,29),(7,30))))))))
assert B==neg(q(31,neg(And(b['MidDomain'],And(b['AppF'],b['AppG'])))))
assert A!=B
# Only the existing exact native calculus is executable proof authority.
rp=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
CORE='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
assert hashlib.sha256((W/'lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py').read_bytes()).hexdigest()==CORE
body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)}
exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env)
replay=env['ns']['replay']
NAMES={'forward':'c1ComposeIntermediateOldToCanonical','reverse':'c1ComposeIntermediateCanonicalToOld'}
EXPECTED={'forward':(14499,112,{'CALL':5300,'MP':7401,'GEN':1796,'SYM':2}),
'reverse':(13126,98,{'CALL':4865,'MP':6701,'GEN':1560})}
def check(c,side):
 assert time.monotonic()-START<25
 assert c['parent_certificate_sha256']==PP and c['source_witness_sha256']==OP and c['full_x0_sha256']==SP
 assert c['templates'][:97]==P['templates'] and len(c['templates'])==98
 assert c['terms'][:len(P['terms'])]==P['terms'] and c['source_pin']==P['source_pin']
 for k in ('parent_q219_library_sha256','pure_adapter_sha256'):assert c[k]==P[k]
 cm=canon(c['terms']);s=c['templates'][-1];nr,ng,rules=EXPECTED[side]
 assert{k:cm[v]for k,v in c['definitions'].items()}=={'OldIntermediateAtMembers29_30':A,'LiteralCanonicalIntermediate9393':B}
 assert c['roots']==[NAMES[side]] and s['name']==NAMES[side]
 assert not s['parameters'] and not s['guards']
 assert cm[s['output']]==(i(A,B)if side=='forward'else i(B,A))
 assert len(s['proof'])==nr and dict(Counter(r['rule']for r in s['proof']))==rules
 ds=[]
 for x,y in s['disequalities']:
  tx,ty=c['terms'][x],c['terms'][y]
  assert tx[0]==ty[0]=='NUM' and type(tx[1])is int and type(ty[1])is int and tx[1]!=ty[1]
  ds.append(tuple(sorted((tx[1],ty[1]))))
 assert len(ds)==len(set(ds))==ng
 # No custom rule or cross-child CALL. The child is the final new template.
 allowed={s['name']for s in P['templates']}
 assert all(r['args'][0]in allowed for r in s['proof']if r['rule']=='CALL')
 assert not any(r['rule']in('HYP','GATE','CODE_ALIAS_R00','SUBST')for s in c['templates']for r in s['proof'])
 done,sizes,depths,counts=replay(c);assert len(done)==98
 return {'templates':len(done),'terms':len(c['terms']),'rows':nr,'guards':ng,
 'rules':rules,'max_expanded_depth':depths[NAMES[side]],
 'closed_GEN_labels':sorted({c['terms'][r['args'][0]][1]for r in s['proof']if r['rule']=='GEN'})}
results={side:check(c,side)for side,c in C.items()}
negatives=[]
def putter(ts):
 ix={tuple(t):j for j,t in enumerate(ts)}
 def term(*z):
  if z not in ix:ix[z]=len(ts);ts.append(list(z))
  return ix[z]
 @lru_cache(None)
 def put(j):
  t=ct[j];return term(*t)if t[0]in('NUM','VAR')else term(t[0],put(t[1]),put(t[2]))
 return term,put
def reject(c,side,label,native=True):
 assert time.monotonic()-START<25
 try:replay(c)if native else check(c,side)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negatives.append(side+':'+label)
 else:raise AssertionError(('corruption accepted',side,label))
for side,cert in C.items():
 for mode in ('source_pin','false_definition','reverse','drop_input','original_members',
 'whole_Compose','swap_graph_roles','omit_mid_domain','HYP','SUBST','selfMP',
 'forward_GEN','undo_binder','colliding_specialization','future_CALL'):
  c=copy.deepcopy(cert);s=c['templates'][-1];term,put=putter(c['terms']);native=True
  if mode=='source_pin':c['source_witness_sha256']='0'*64;native=False
  elif mode=='false_definition':
   c['definitions']['LiteralCanonicalIntermediate9393']=c['definitions']['OldIntermediateAtMembers29_30'];native=False
  elif mode in ('reverse','drop_input','original_members','whole_Compose','swap_graph_roles','omit_mid_domain'):
   left,right=(A,B)if side=='forward'else(B,A)
   if mode=='reverse':out=i(right,left)
   elif mode=='drop_input':out=right
   elif mode=='original_members':out=i(OLD,B)if side=='forward'else i(B,OLD)
   elif mode=='whole_Compose':out=i(ocompose,ncompose)if side=='forward'else i(ncompose,ocompose)
   else:
    wrong=lex(B,((23,25),(25,23)))if mode=='swap_graph_roles'else neg(q(31,neg(And(b['AppF'],b['AppG']))))
    out=i(A,wrong)if side=='forward'else i(wrong,A)
   s['output']=put(out);s['proof'][s['endpoint']]['formula']=s['output']
  elif mode in ('HYP','SUBST'):s['proof'][0]['rule']=mode
  elif mode=='selfMP':
   j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
  elif mode=='forward_GEN':next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
  elif mode=='undo_binder':
   actual,wrong=(31,33)if side=='forward'else(33,31)
   r=next(r for r in s['proof']if r['rule']=='GEN'and c['terms'][r['args'][0]]==['NUM',actual])
   r['args'][0]=term('NUM',wrong)
  elif mode=='colliding_specialization':
   r=next(r for r in s['proof']if r['rule']=='CALL'and r['args'][0]=='nativeSpecializationQuantifiedInputs')
   r['args'][1][0]=r['args'][1][1]
  else:next(r for r in s['proof']if r['rule']=='CALL')['args'][0]=s['name']
  reject(c,side,mode,native)
 for k in (0,20,40,60,80,EXPECTED[side][1]-1):
  c=copy.deepcopy(cert);del c['templates'][-1]['disequalities'][k]
  reject(c,side,'missing_disequality_'+str(k))
report={'utc':datetime.now(timezone.utc).isoformat(),
 'status':'INDEPENDENT_C1_COMPOSE_INTERMEDIATE_BOTH_DIRECTIONS_PASS',
 'certificate_pins':CP,'note_pins':NOTES,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'source_reader_sha256':SOURCE_READER,'syntax_helper_sha256':UP,'reader_sha256':RP,'reader_core_sha256':CORE,
 'source_sha256':SP,'whole_witness_sha256':OP,'parent_sha256':PP,
 'source_roles':{'old':[32530,32521,30840,30891,32512],'actual':[9402,9393,1006,2933,2770]},
 'graph_order':[23,25],'same_output_witness':[27,28],
 'local_member_definition_map':[[6,29],[7,30]],'native_paid_intermediate_change':[33,31],
 'free_labels':[1,23,25,29,30],'checks':results,'negative_controls':negatives,
 'seconds':time.monotonic()-START,
 'scope':'Exact finite native bidirectionality of intermediate existential at locally defined free members29/30. No inferred outer6/7 binder change, full Compose, Fun/P/U/C1 or kernel theorem.'}
assert report['seconds']<25
out=HERE/'c1-compose-intermediate-independent-check.json';assert not out.exists()
out.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps(report))
