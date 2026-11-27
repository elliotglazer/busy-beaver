"""Independent exact forward output-PT Gamma4 source and native audit."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
OWN=Path(__file__).resolve().parent;W=OWN.parents[1];START=time.monotonic()
H=W/'lanes/q-machine/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';K=W/'lanes/k-schema/viable-alternative'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
ref=H/'review_deep_reverse_u_ps_gamma6.py';REF='a212f02a56157c6338507b8ab4b45a6ac8acde7a410e2c8d4872893b8f882b10';assert sha(ref)==REF
names={'load','mk','import_','im','both','ex','ad','fv','rename_free','nthconj','labs','Nb','Sing','Double','Pair','App','Well','hd','ha','he','hs','hb','hp','happ','hw'}
fns=[n for n in ast.parse(ref.read_text()).body if isinstance(n,ast.FunctionDef)and n.name in names];assert{n.name for n in fns}==names
exec(compile(ast.Module(body=fns,type_ignores=[]),str(ref)+'[syntax only]','exec'))
ts=[];ix={};N=lambda n:mk('NUM',n);F=N(1);I=lambda a,b:mk('I',a,b);Q=lambda x,a:mk('Q',N(x),a);R=lambda x,y:mk('R',N(x),N(y));Not=lambda a:I(a,F);And=lambda a,b:Not(I(a,Not(b)));Iff=lambda a,b:And(I(a,b),I(b,a));Ex=lambda x,a:Not(Q(x,Not(a)));Or=lambda a,b:I(Not(a),b)
D=lambda x:Q(2,I(R(1,2),R(x,2)));All=lambda x,a:Q(x,I(D(x),a));ExD=lambda x,a:Ex(x,And(D(x),a))
CP='8c4ca03626f4f2d3ecb2a0489935430cd9fff38fe2d69b70d5ea978dfed245a0';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';OP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';UP='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535';IP='0a11951069c2408f37152265e335a2f85fd4272d8bb928bac1f4943c5f1436af'
NP='941f90322f58be6e40eb8b53742c07d0fc4aa8f6cc643b0e2154e1834d34ef9a';assert sha(H/'native-u-output-pt-gamma4-forward-proof.txt')==NP
C=load(H/'native-u-output-pt-gamma4-forward-certificate.json',CP);X=load(K/'x0-full-definition-block-v1.json',XP);O=load(K/'native-c2-whole-witness-coordinate-certificate.json',OP);P=load(K/'native-neighborhood-probe-change-certificate.json',PP);U=load(H/'native-old-u-four-outer-linked-certificate.json',UP);T=load(M/'forward-output-pt-exact-intake.json',IP)
# Recover actual and old U from the two genuine complete surrounding payloads.
j=import_(X,X['roots']['X0Constant_X17'])
for z in(19,20,21):_,j=ad(j,z)
for _ in range(5):_,j=im(j)
_,j=both(ex(j,22));_,j=both(ex(j,23));_,j=both(j);_,j=both(j);actualU,_=both(j);assert actualU==import_(X,13199)
oldroot=next(s for s in O['templates']if s['name']=='c2Coordinates_emptySourceHasTypedUConstantMapWitnessFixed')['output'];_,j=im(import_(O,oldroot));_,j=both(ex(j,22));j,_=both(ex(j,23))
for _ in range(3):_,j=both(j)
oldU,_=both(j);assert oldU==import_(O,18676)
def uparts(j,ls):
 for v in ls[:2]:_,j=ad(j,v)
 _,j=im(j);ps,j=im(j);_,j=both(ex(j,ls[2]));_,j=both(ex(j,ls[3]));well,j=both(j);pt,union=both(j);return ps,pt,well,union
aps,apt,_,_=uparts(actualU,(24,25,26,27));ops,opt,_,_=uparts(oldU,(40,41,42,43));ups,upt,_,_=uparts(import_(U,U['definitions']['OuterAlignedOldU']),(24,25,26,27))
assert aps==import_(X,12236)and apt==import_(X,13164)and opt==import_(O,7457)and upt==import_(U,1214)==import_(U,U['definitions']['AlignedOldPT'])
def pparts(j,labels):
 for v in labels:_,j=ad(j,v)
 well,j=im(j);sub,p0=im(j);return p0,well,sub
op0,_,_=pparts(opt,(17,20));up0,_,_=pparts(upt,(17,20));ap0,_,_=pparts(apt,(28,29));assert op0==up0==import_(O,7385)and ap0==import_(X,13158)
captures=[]
@lru_cache(None)
def safe(j,x,y):
 if x==y or x not in fv(j):return j
 t=ts[j]
 if t[0]=='R':return R(*(y if ts[v][1]==x else ts[v][1]for v in t[1:]))
 if t[0]=='I':return I(safe(t[1],x,y),safe(t[2],x,y))
 assert t[0]=='Q';z=ts[t[1]][1];b=t[2]
 if z==x:return j
 if z==y:
  fresh=1+max({x,y}|set(labs(b)));captures.append([x,y,z,fresh]);return Q(fresh,safe(safe(b,z,fresh),x,y))
 return Q(z,safe(b,x,y))
assert upt==safe(opt,42,26)and fv(apt)==fv(upt)=={1,26}
captures.clear();whole=safe(op0,17,28);assert captures==[[17,28,28,101]]
A=nthconj(whole,4);B=nthconj(ap0,4);assert B==import_(X,12722)
assert nthconj(op0,4)==import_(O,6798)and A==safe(import_(O,6798),17,28)==rename_free(import_(O,6798),17,28)
assert fv(A)==fv(B)=={1,28}and import_(T,T['roots']['old_common_P0'])==whole
assert import_(T,T['clauses'][4]['old_common_conjunct'])==A and import_(T,T['clauses'][4]['actual_conjunct'])==B
assert T['whole_capture_events']==captures and T['clauses'][4]['capture_events']==[]
# Reconstruct both full R-only equality filters, including all domain/Pair/App/probe expansions.
def oldeq(row):return ExD(22,ExD(23,And(Well(22,23),All(6,All(7,Iff(App(22,6,7),And(App(row,6,7),Nb(6,7))))))))
def neweq(row):return he(11,lambda out,d:he(d,lambda s,dd:And(hw(out,s,dd),ha(dd,lambda x,d3:ha(d3,lambda y,d4:Iff(happ(out,x,y,d4),And(happ(row,x,y,d4),Nb(x,y,4096))))))))
assert A==oldeq(28)and B==neweq(28)
assert A!=safe(import_(O,6798),17,26)and B!=import_(X,11794)and B!=import_(X,11048)
def fields(j,labels):
 out,s,x,y=labels;dout,j=both(ex(j,out));ds,j=both(ex(j,s));well,fil=both(j);dx,j=ad(fil,x);dy,mat=ad(j,y);lr,rl=both(mat);at,meet=im(lr);assert im(rl)==(meet,at);ar,nb=both(meet);return{'Well':well,'Filter':fil,'AppT':at,'AppR':ar,'Nb':nb,'domains':[dout,ds,dx,dy]}
af=fields(A,(22,23,6,7));bf=fields(B,(30,31,32,33));assert af['Nb']==Nb(6,7)and bf['Nb']==Nb(32,33,4096)
assert af['AppR']==App(28,6,7)and bf['AppR']==happ(28,32,33,15)
NAME='oldOutputPTGamma4At28ToActual12722';sc=C['templates'][-1]
assert C['source_pin']==P['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
assert C['templates'][:97]==P['templates']and C['terms'][:len(P['terms'])]==P['terms']and len(C['templates'])==98
assert C['parent_certificate_sha256']==PP and C['old_witness_sha256']==OP and C['definition_source_sha256']==XP and C['paid_outer_U_sha256']==UP and C['PT_intake_sha256']==IP
assert C['actual_U_PT_P0_Gamma4']==[13199,13164,13158,12722]and C['old_U_PT_P0_Gamma4']==[18676,7457,7385,6798]and C['paid_old_PT']==1214 and C['whole_matrix_substitution']==[17,28]
assert {k:import_(C,v)for k,v in C['definitions'].items()}=={'OldOutputPTGamma4At28':A,'ActualOutputPTGamma4_12722':B}
assert C['roots']==[NAME]and sc['name']==NAME and not sc['parameters']and not sc['guards']and import_(C,sc['output'])==I(A,B)
assert len(sc['proof'])==26551 and len(sc['disequalities'])==177 and len(C['terms'])<50000
for x,y in sc['disequalities']:assert C['terms'][x][0]==C['terms'][y][0]=='NUM'and C['terms'][x][1]!=C['terms'][y][1]
assert not any(r['rule']in('HYP','SUBST','CODE_ALIAS_R00')for s in C['templates']for r in s['proof'])
probe=Counter(r['args'][0]for r in sc['proof']if r['rule']=='CALL'and r['args'][0].startswith('neighborhoodProbe'));assert probe=={'neighborhoodProbe100To4096':10,'neighborhoodProbe4096To100':10}
# Replay all actual 98 native templates, including the 97 parent proofs.
rp=M/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert sha(rp)==RP;body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];done,_,_,counts=replay(C);assert len(done)==98 and not counts.get('CODE_ALIAS_R00',0)
negative=[]
def reject(c,label):
 assert time.monotonic()-START<25
 try:replay(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('accepted corruption',label))
for mode in('reverse','falsity','PS_output','shallow_output','wrong_row','HYP','SUBST','selfMP','forwardGEN','wrongGEN','guard0','guard44','guard88','guard132','guard176','probe_forward','probe_backward'):
 c=copy.deepcopy(C);s=c['templates'][-1];it={tuple(t):i for i,t in enumerate(c['terms'])}
 def put(j):
  t=ts[j];z=t if t[0]=='NUM'else(t[0],put(t[1]),put(t[2]))
  if z not in it:it[z]=len(c['terms']);c['terms'].append(list(z))
  return it[z]
 if mode in('reverse','falsity','PS_output','shallow_output','wrong_row'):
  f={'reverse':I(B,A),'falsity':F,'PS_output':I(A,import_(X,11794)),'shallow_output':I(A,import_(X,11048)),'wrong_row':I(safe(import_(O,6798),17,26),B)}[mode]
  s['output']=put(f);s['proof'][s['endpoint']]['formula']=s['output']
 elif mode in('HYP','SUBST'):s['proof'][0]['rule']=mode
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='forwardGEN':next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
 elif mode=='wrongGEN':next(r for r in s['proof']if r['rule']=='GEN')['args'][0]=put(N(28))
 elif mode.startswith('guard'):del s['disequalities'][int(mode[5:])]
 else:
  old,new=('neighborhoodProbe100To4096','neighborhoodProbe4096To100')if mode=='probe_forward'else('neighborhoodProbe4096To100','neighborhoodProbe100To4096')
  next(r for r in s['proof']if r['rule']=='CALL'and r['args'][0]==old)['args'][0]=new
 reject(c,mode)
result={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_FORWARD_OUTPUT_PT_GAMMA4_NATIVE_PASS','certificate_sha256':CP,'note_sha256':NP,'checker_sha256':sha(Path(__file__)),'syntax_reader_sha256':REF,'native_reader_sha256':RP,'source_sha256':XP,'old_witness_sha256':OP,'probe_parent_sha256':PP,'paid_outer_U_sha256':UP,'intake_sha256':IP,'actual_source_path':[13199,13164,13158,12722],'old_source_path':[18676,7457,7385,6798],'paid_old_PT':1214,'whole_matrix_substitution':[17,28],'initial_capture_events':captures,'free_labels':[1,28],'binders':{'old_output':[22,23],'actual_output':[30,31],'old_members':[6,7],'actual_members':[32,33]},'native_templates':98,'new_rows':26551,'guards':177,'terms':len(C['terms']),'probe_CALLs':dict(probe),'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact forward output-PT Gamma4 only. Paid outer-U packet consumed for source identification, not as a new proof assumption. No principal P alpha, whole PT/P0/U/C2 or Lean/MM0 claim.'}
assert result['seconds']<25;out=OWN/'forward-pt-gamma4-independent-check.json';out.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8',newline='\n');print(json.dumps(result));print('receipt_sha256',sha(out))
