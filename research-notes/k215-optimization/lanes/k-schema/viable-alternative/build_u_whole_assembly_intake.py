"""Source-only exact whole-U assembly intake; no proof or assumed import rule."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import hashlib,json,time,copy
H=Path(__file__).resolve().parent;W=H.parents[2];Q=W/'lanes/q-machine/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus';M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
spec={
'source':(H/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'),
'whole_witness':(H/'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'),
'outer':(Q/'native-old-u-four-outer-linked-certificate.json','d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535'),
'domains':(Q/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
'input_well':(Q/'native-u-input-well24support25-certificate.json','516eda7541ff4751c5f7db988c6ca1a2f28b13edd940b861502d410e5bb2bf71'),
'output_well':(E/'native-c2-shared-well26support27-v2-certificate.json','1bc77186dd6c655491d1b33eb90f9d4b963809fbbcfef419d21a8a2117f60597'),
'union':(Q/'native-actual-c2-u-union-certificate.json','75a117a822fecf5063d569d8852a543e7ec47168a6458a2f68cc5a814a790e5a'),
'reverse_PS':(Q/'native-u-ps-whole-p-reverse-linked-certificate.json','cde99be56e31b5ce7ecf56df9a6269532bf8ad43f1ae583d2aff03b1e97ac537')}
cs={}
for k,(p,pin) in spec.items():
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;cs[k]=json.loads(raw)
def num(c,j,n):return c['terms'][j]==['NUM',n]
def imp(c,j):t=c['terms'][j];assert t[0]=='I';return t[1:]
def conj(c,j):
 q,f=imp(c,j);assert num(c,f,1);a,nb=imp(c,q);b,f=imp(c,nb);assert num(c,f,1);return a,b
def allD(c,j):
 t=c['terms'][j];assert t[0]=='Q';v=c['terms'][t[1]];assert v[0]=='NUM';d,b=imp(c,t[2]);return v[1],d,b
def exD(c,j):
 q,f=imp(c,j);assert num(c,f,1);z=c['terms'][q];assert z[0]=='Q';v=c['terms'][z[1]];assert v[0]=='NUM';b,f=imp(c,z[2]);assert num(c,f,1);d,b=conj(c,b);return v[1],d,b
def ufields(c,j,labels):
 ss,dS,j=allD(c,j);sc,dSC,j=allD(c,j);ws,j=imp(c,j);ps,j=imp(c,j);tt,dT,j=exD(c,j);tc,dTC,j=exD(c,j);wt,j=conj(c,j);pt,union=conj(c,j)
 assert [ss,sc,tt,tc]==list(labels)
 return {'D_S':dS,'D_supportS':dSC,'WellS':ws,'PS':ps,'D_T':dT,'D_supportT':dTC,'WellT':wt,'PT':pt,'Union':union}
S,O=cs['source'],cs['outer'];j=S['roots']['X0Constant_X17']
for label in(19,20,21):x,d,j=allD(S,j);assert x==label
for _ in range(5):_,j=imp(S,j)
x,d,j=exD(S,j);assert x==22;x,d,j=exD(S,j);assert x==23 and j==13449
for _ in range(2):_,j=conj(S,j)
u,_=conj(S,j);assert u==13199
old=ufields(O,O['definitions']['OuterAlignedOldU'],(24,25,26,27));actual=ufields(S,u,(24,25,26,27))
assert [old[k]for k in('WellS','PS','WellT','PT','Union')]==[947,1163,970,1214,1223]
assert [actual[k]for k in('D_S','D_supportS','WellS','PS','D_T','D_supportT','WellT','PT','Union')]==[34,375,9788,12236,380,589,9850,13164,13175]
terms=[];ix={}
def t(k,*a):
 z=(k,*a)
 if z not in ix:assert len(terms)<50000;ix[z]=len(terms);terms.append(list(z))
 return ix[z]
def import_term(c,j,binding=None):
 binding=binding or {};memo={}
 def go(j):
  if j in binding:return binding[j]
  if j in memo:return memo[j]
  z=c['terms'][j]
  if z[0] in('I','Q','R','E'):r=t(z[0],go(z[1]),go(z[2]))
  else:assert z[0]=='NUM',z;r=t(*z)
  memo[j]=r;return r
 return go(j)
oldF={k:import_term(O,j)for k,j in old.items()};newF={k:import_term(S,j)for k,j in actual.items()}
oldU=import_term(O,O['definitions']['OldU18676']);alignedU=import_term(O,O['definitions']['OuterAlignedOldU']);actualU=import_term(S,u)
assert import_term(cs['whole_witness'],18676)==oldU and import_term(O,O['output'])==t('I',oldU,alignedU)
def export_formula(alias,name,args=()):
 c=cs[alias];s=next(s for s in c['templates']if s['name']==name);assert not s['guards']and len(s['parameters'])==len(args);bind=dict(zip(s['parameters'],[t('NUM',x)for x in args]))
 for a,b in s['disequalities']:
  x,y=terms[import_term(c,a,bind)],terms[import_term(c,b,bind)];assert x[0]==y[0]=='NUM'and x[1]!=y[1]
 return import_term(c,s['output'],bind)
suppliers=[]
def supplier(field,alias,export,direction,args=()):
 left,right=(newF[field],oldF[field]) if direction=='actual_to_old' else (oldF[field],newF[field]);goal=t('I',left,right);assert export_formula(alias,export,args)==goal
 suppliers.append({'field':field,'variance':direction,'parent':alias,'export':export,'args':list(args),'input':left,'output':right,'goal':goal})
for label,field in[(24,'D_S'),(25,'D_supportS')]:supplier(field,'domains','domainFreshToProbe2','actual_to_old',(label,label+1))
supplier('WellS','input_well','actual9788ToOldWell24Support25','actual_to_old')
assert import_term(cs['reverse_PS'],cs['reverse_PS']['output'])==t('I',newF['PS'],oldF['PS'])
suppliers.append({'field':'PS','variance':'actual_to_old','parent':'reverse_PS','export':'exact_linked_conclusion','input':newF['PS'],'output':oldF['PS'],'goal':t('I',newF['PS'],oldF['PS'])})
for label,field in[(26,'D_T'),(27,'D_supportT')]:supplier(field,'domains','domainProbe2ToFresh','old_to_actual',(label,label+1))
supplier('WellT','output_well','oldWell26Support27ToActual9850','old_to_actual')
supplier('Union','union','fixedUnion22_24_26ToActualC2Union','old_to_actual')
# Source only. Rebuild the proposed intermediate retaining exactly old PT.
F=t('NUM',1)
def N(a):return t('I',a,F)
def A(a,b):return N(t('I',a,N(b)))
def Qv(x,b):return t('Q',t('NUM',x),b)
def XD(x,d,b):return N(Qv(x,N(A(d,b))))
def buildU(f):return Qv(24,t('I',f['D_S'],Qv(25,t('I',f['D_supportS'],t('I',f['WellS'],t('I',f['PS'],XD(26,f['D_T'],XD(27,f['D_supportT'],A(f['WellT'],A(f['PT'],f['Union']))))))))))
assert buildU(oldF)==alignedU and buildU(newF)==actualU
hybrid=buildU({**newF,'PT':oldF['PT']})
@lru_cache(None)
def fv(j):
 z=terms[j]
 if z[0]=='NUM':return frozenset()
 if z[0]=='R':return frozenset([terms[z[1]][1],terms[z[2]][1]])
 if z[0]=='I':return fv(z[1])|fv(z[2])
 assert z[0]=='Q';return fv(z[2])-{terms[z[1]][1]}
assert fv(oldU)==fv(alignedU)==fv(actualU)==fv(hybrid)=={1,22}
for fields in(oldF,newF):
 assert fv(fields['WellS'])=={1,24,25} and fv(fields['PS'])=={1,24}
 assert fv(fields['WellT'])=={1,26,27} and fv(fields['PT'])=={1,26}
 assert fv(fields['Union'])=={1,22,24,26}
# Genuine native proofs for all finite non-P suppliers are replayed here.
r=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(r.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';v={'__file__':str(r)};exec(compile(r.read_text().split('SUBPIN=')[0],str(r),'exec'),v);counts={}
for alias in('domains','input_well','output_well','union'):
 done,*_=v['ns']['replay'](cs[alias]);assert len(done)==len(cs[alias]['templates']);counts[alias]=len(done)
neg=[]
for field in('D_S','D_supportS','WellS','PS','D_T','D_supportT','WellT','Union'):
 a,b=oldF[field],newF[field];assert a!=b;expected=next(s['goal']for s in suppliers if s['field']==field);assert t('I',b,a)!=expected if next(s['variance']for s in suppliers if s['field']==field)=='old_to_actual' else t('I',a,b)!=expected;neg.append('reject reversed '+field)
assert import_term(cs['whole_witness'],7457)!=oldF['PT'];neg.append('raw oldPT7457 is not paid oldPT1214')
assert import_term(cs['whole_witness'],7436)!=oldF['PS'];neg.append('raw oldPS7436 is not paid oldPS1163')
assert oldF['PS']!=oldF['PT'];neg.append('input P cannot replace output P')
artifact={'format':'source-only-exact-whole-u-assembly-intake-v1','terms':terms,'source_pins':{k:{'path':str(p.relative_to(W)),'sha256':pin}for k,(p,pin)in spec.items()},'old_field_ids':old,'actual_field_ids':actual,'old_fields':oldF,'actual_fields':newF,'roots':{'OldU18676':oldU,'PaidOuterAlignedU1247':alignedU,'ActualU13199':actualU,'ProposedPartialUWithExactOldPT_UNPROVED':hybrid,'WholeUGoal_UNPROVED':t('I',oldU,actualU),'ImmediatePartialGoal_UNPROVED':t('I',alignedU,hybrid)},'ready_suppliers':suppliers,'missing':[{'field':'PT','input':oldF['PT'],'output':newF['PT'],'goal':t('I',oldF['PT'],newF['PT']),'proof_export':None,'scope':'Exact paid-oldPT1214 to literal13164; forthcoming whole PT proof must match both exactly.'}],'proof':None,'status':'SOURCE_INTAKE_ONLY_NO_NEW_U_PROOF','scope':'Non-P finite suppliers replayed and exact endpoints matched; reversePS is source-matched to its separately reviewed linked conclusion. Quantifier assembly and wholeU remain unproved.'}
raw=(json.dumps(artifact,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-START<25
p=H/'whole-u-exact-assembly-intake.json';assert not p.exists();p.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'SOURCE_ENDPOINT_RECOVERY_PASS_NO_NEW_U_PROOF','artifact_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'native_parent_replays':counts,'endpoint_negative_controls':neg,'seconds':time.monotonic()-START,'builder_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
p=H/'whole-u-exact-assembly-intake-check.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
