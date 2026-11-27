"""Independent exact output-PT reverse Gamma4 source and native audit."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';START=time.monotonic()
path=H/'inspect-old-side-u-frontier-v3.py';SR='2d6532b0983616c0b50455918fead8a9a5f35af80dd4dce537d6432eb72da517';assert hashlib.sha256(path.read_bytes()).hexdigest()==SR
text=path.read_text();mark='\n# Index earlier proof';assert text.count(mark)==1
src={'__file__':str(path)};exec(compile(text.split(mark)[0],str(path),'exec'),src)
t=src['ts'];mk=src['mk'];N=src['N'];I=src['I'];Q=src['Q'];F=src['F'];im=src['it'];sub=src['sub'];fv=src['fv'];both=src['both'];ex=src['ex'];parts=src['imp']
A=src['cl1'][4];B=src['cl2'][4];cw=src['C']['c1_witness'];cs=src['C']['specialization']
assert src['pt1']==im(cw,7457)and src['pt2']==im(cs,1111)
assert src['a'][-1]==im(cw,7385)and src['b'][-1]==im(cs,1065)
assert A==im(cw,6798)and B==im(cs,478)and fv(A)==fv(B)=={1,17}
assert fv(src['pt1'])==fv(src['pt2'])=={1,42}
SP=src['PINS']['specialization'];WP=src['PINS']['c1_witness'];BP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';CP='c7dabcf3d5f0b3c190b3c19ce77b9785fc97728ebb76f909ca2254e01a112bb7'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;c=json.loads(raw);assert len(c['terms'])<50000;return c
C=load(K/'native-old-side-output-pt-gamma4-reverse-certificate.json',CP);base=load(K/'native-neighborhood-probe-change-certificate.json',BP)
# Reuse only an independently reviewed, explicit definition parser class.
path=K/'review_c3_cycle_p0_gamma4.py';OP='1348ea3f67bc9d010f64f50f75555a95aeb19575f798ed0f39dec4eec697b965';assert hashlib.sha256(path.read_bytes()).hexdigest()==OP
cls=next(s for s in ast.parse(path.read_text()).body if isinstance(s,ast.ClassDef)and s.name=='Ops');ns={};exec(compile(ast.Module(body=[cls],type_ignores=[]),str(path),'exec'),ns);Ops=ns['Ops']
shapeA=Ops(cw).gamma4(6798,17,(27,28,6,7),100);shapeB=Ops(cs).gamma4(478,17,(22,23,6,7),100)
# The actual outputP enclosing guards are also decoded; no inputPS alias is used.
for c,pt,support in ((cw,7457,21),(cs,1111,20)):
 o=Ops(c);_,_,j=o.allD(pt,17);_,_,j=o.allD(j,support);well,j=o.im(j);subset,p0=o.im(j);o.well(well,17,support,100);o.subset(subset,17,42,(6,7),100)
@lru_cache(None)
def labs(j):
 a=t[j]
 if a[0]=='NUM':return frozenset()
 if a[0]in('R','E'):return frozenset(t[k][1]for k in a[1:])
 if a[0]=='I':return labs(a[1])|labs(a[2])
 assert a[0]=='Q';return labs(a[2])|{t[a[1]][1]}
AND=lambda a,b:I(I(a,I(b,F)),F);EX=lambda z,a:I(Q(z,I(a,F)),F)
body=ex(A,27);assert 22 not in labs(body)
first=sub(body,27,22);dr,j=both(first);body2=ex(j,28);assert 23 not in labs(body2)
second=sub(body2,28,23);assert EX(22,AND(dr,EX(23,second)))==B
# Syntax identity above is only source checking. The actual proof is replayed below.
POS={'source_U':18676,'target_U':4047,'source_output_PT':7457,'target_output_PT':1111,'source_P0':7385,'target_P0':1065,'clause_index':4,'source_clause':6798,'target_clause':478}
meta={'source_plan_sha256':('old-side-u-current-assembly-plan-v4.txt','489818489c6d405f931e8b4d2f6a8a9d122a6431d12a263bf4d4a48dd462fac4'),'source_manifest_sha256':('old-side-u-current-source-manifest-v4.json','5dc099551700950763d9968252c9a35aae906094a5b9e3ca7ce5705aa75056ce'),'source_intake_sha256':('old-side-u-current-source-intake-v3.json','e010601d57fdcd73ce3fa4dd556e5835cfb06c8984f5ab3914f003ce39fa0371')}
for key,(fn,pin)in meta.items():assert hashlib.sha256((H/fn).read_bytes()).hexdigest()==pin
path=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(path.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(path.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(path)};exec(compile(ast.Module(body=body,type_ignores=[]),str(path),'exec'),env);replay=env['ns']['replay'];NAME='oldSideOutputPTGamma4C1ToSpecializedC2'
def check(c):
 assert time.monotonic()-START<25 and len(c['terms'])<50000
 assert c['format']=='native-old-side-output-pt-gamma4-reverse-v1'
 assert c['source_specialization_sha256']==SP and c['C1_witness_sha256']==WP and c['source_positions']==POS
 for key,(_,pin)in meta.items():assert c[key]==pin
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'and c['parent_certificate_sha256']==BP
 assert len(c['templates'])==98 and c['templates'][:97]==base['templates']and c['terms'][:len(base['terms'])]==base['terms']
 assert c['roots']==[NAME];r=c['templates'][-1];assert r['name']==NAME and not r['parameters']and not r['guards']
 assert set(c['definitions'])=={'SourceC1Gamma4','TargetSpecializedC2Gamma4'}
 assert im(c,c['definitions']['SourceC1Gamma4'])==A and im(c,c['definitions']['TargetSpecializedC2Gamma4'])==B and im(c,r['output'])==I(A,B)
 assert len(r['proof'])==3270 and len(r['disequalities'])==45
 assert all(c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]for a,b in r['disequalities'])
 parentnames={q['name']for q in base['templates']}
 assert all(row['args'][0]in parentnames for row in r['proof']if row['rule']=='CALL')
 d,sz,dp,ct=replay(c);assert not ct.get('CODE_ALIAS_R00',0);return d,ct
proved,counts=check(C);negative=[]
def put(c,j):
 pool={tuple(a):i for i,a in enumerate(c['terms'])}
 @lru_cache(None)
 def go(v):
  a=t[v];k=a if a[0]=='NUM'else(a[0],go(a[1]),go(a[2]))
  if k not in pool:pool[k]=len(c['terms']);c['terms'].append(list(k))
  return pool[k]
 return go(j)
def reject(label,edit,direct=False):
 b=copy.deepcopy(C);edit(b)
 try:replay(b)if direct else check(b)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError(('corrupt reverse clause accepted',label))
for k in(0,22,44):reject('required guard removed '+str(k),lambda c,k=k:c['templates'][-1]['disequalities'].pop(k),True)
for rule in('HYP','SUBST','ALPHA'):reject('unpaid rule '+rule,lambda c,rule=rule:c['templates'][-1]['proof'][0].__setitem__('rule',rule),True)
def selfmp(c):
 r=c['templates'][-1]['proof'];j=next(i for i,v in enumerate(r)if v['rule']=='MP');r[j]['args'][0]=j
reject('self MP',selfmp,True)
def wronggen(c):
 row=next(r for r in c['templates'][-1]['proof']if r['rule']=='GEN');row['args'][0]=put(c,N(17))
reject('wrong GEN label',wronggen,True)
reject('forward direction instead',lambda c:c['templates'][-1].__setitem__('output',put(c,I(B,A))),True)
reject('unconditional target',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['TargetSpecializedC2Gamma4']))
reject('inputPS rather than actual outputPT',lambda c:c['source_positions'].__setitem__('source_output_PT',7436))
reject('wrong fifth conjunct',lambda c:c['source_positions'].__setitem__('clause_index',3))
reject('source clause swapped',lambda c:c['definitions'].__setitem__('SourceC1Gamma4',c['definitions']['TargetSpecializedC2Gamma4']))
reject('target clause swapped',lambda c:c['definitions'].__setitem__('TargetSpecializedC2Gamma4',c['definitions']['SourceC1Gamma4']))
reject('wrong source pin',lambda c:c.__setitem__('source_specialization_sha256','0'*64))
reject('changed inherited axiom',lambda c:c['templates'][0].__setitem__('output',c['definitions']['SourceC1Gamma4']))
# Source-specific semantic corruptions: preserve form but alter the target meaning.
nb=im(cs,shapeB['neighborhood']);rowhalf,_=both(nb)
@lru_cache(None)
def replace(j,old,new):
 if j==old:return new
 a=t[j]
 if a[0]=='NUM':return j
 return mk(a[0],replace(a[1],old,new),replace(a[2],old,new))
wrongColumn=replace(B,nb,rowhalf);wrongInput=sub(B,17,22)
reject('neighborhood column half dropped',lambda c:c['templates'][-1].__setitem__('output',put(c,I(A,wrongColumn))))
reject('source App row17 replaced',lambda c:c['templates'][-1].__setitem__('output',put(c,I(A,wrongInput))))
assert len(negative)==18 and len(t)<50000 and time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_REVERSE_OUTPUT_PT_GAMMA4_PASS','certificate_sha256':CP,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_reader_sha256':SR,'definition_decoder_sha256':OP,'source_positions':POS,'source_shape':shapeA,'target_shape':shapeB,'source_free_labels':[1,17],'enclosing_PT_free_labels':[1,42],'selected_witness_changes':[[27,22],[28,23]],'capture_events':[],'native_templates':len(proved),'root_rows':3270,'guards':45,'all_root_CALLs_from_literal_97_parent':True,'forward_proof_consumed':False,'negative_controls':negative,'working_terms':len(t),'seconds':time.monotonic()-START,'source_review_conditions':[],'scope':'Only exact fifth reverse outputPT clause6798->478. No reverseP0/PT/U/X0 or kernel claim.'}
raw=(json.dumps(report,indent=2)+'\n').encode()
with(H/'old-side-output-pt-gamma4-reverse-independent-check.json').open('xb')as f:f.write(raw)
print(raw.decode())
