"""Source-only old-side frontier inventory. No native engine or producer imports."""
from pathlib import Path
from functools import lru_cache
import json, hashlib, time
ROOT=Path(__file__).resolve().parents[3]
OUT=Path(__file__).resolve().parent
START=time.monotonic()
E='lanes/equality-seed/full-q-n-calculus/'
K='lanes/k-schema/viable-alternative/'
M='lanes/logical-basis/bb195-metatheory/'
inputs={}
def load(path,pin=None):
 raw=(ROOT/path).read_bytes(); h=hashlib.sha256(raw).hexdigest()
 assert len(raw)<3*1048576 and (pin is None or h==pin)
 d=json.loads(raw); ts=d.get('terms',[]); count=len(ts) if isinstance(ts,list) else ts
 assert isinstance(count,int) and count<50000
 inputs[path]={'sha256':h,'bytes':len(raw),'terms':count}
 return d
W=load(K+'native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86')
C2=load(K+'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad')
SP=load(E+'native-whole-c2-u-specialization22-to27-linked-certificate.json','aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6')
X=load(K+'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')
t=[];ix={}
def node(*r):
 if r not in ix:ix[r]=len(t);t.append(r)
 return ix[r]
def importer(d):
 @lru_cache(None)
 def go(j):
  r=d['terms'][j]
  return node(*r) if r[0]=='NUM' else node(r[0],go(r[1]),go(r[2]))
 return go
N=lambda v:node('NUM',v)
I=lambda a,b:node('I',a,b)
Q=lambda v,b:node('Q',N(v),b)
R=lambda a,b:node('R',N(a),N(b))
F=N(1)
neg=lambda a:I(a,F)
And=lambda a,b:neg(I(a,neg(b)))
Ex=lambda v,a:neg(Q(v,neg(a)))
def imp(j):assert t[j][0]=='I';return t[j][1:]
def both(j):
 a,f=imp(j); assert f==F
 a,b=imp(a);b,f=imp(b);assert f==F;return a,b
def ad(j,v):assert t[j][0]=='Q' and t[t[j][1]]==('NUM',v);return imp(t[j][2])
def ex(j,v):
 q,f=imp(j);assert f==F and t[q][0]=='Q' and t[t[q][1]]==('NUM',v)
 b,f=imp(t[q][2]);assert f==F;return b
def ed(j,v):return both(ex(j,v))
@lru_cache(None)
def fv(j):
 r=t[j]
 if r[0]=='NUM':return frozenset()
 if r[0]=='R':return frozenset(t[k][1] for k in r[1:])
 if r[0]=='I':return fv(r[1])|fv(r[2])
 assert r[0]=='Q';return fv(r[2])-{t[r[1]][1]}
@lru_cache(None)
def labs(j):
 r=t[j]
 if r[0]=='NUM':return frozenset()
 if r[0]=='R':return frozenset(t[k][1] for k in r[1:])
 if r[0]=='I':return labs(r[1])|labs(r[2])
 assert r[0]=='Q';return labs(r[2])|{t[r[1]][1]}
@lru_cache(None)
def sub(j,a,b):
 if a==b or a not in fv(j):return j
 r=t[j]
 if r[0]=='R':return R(*[b if t[k][1]==a else t[k][1] for k in r[1:]])
 if r[0]=='I':return I(sub(r[1],a,b),sub(r[2],a,b))
 assert r[0]=='Q';v=t[r[1]][1];body=r[2]
 if v==a:return j
 if v==b:
  fresh=1+max(labs(body)|{a,b});body=sub(body,v,fresh);v=fresh
 return Q(v,sub(body,a,b))
wi,ci,si,xi=map(importer,[W,C2,SP,X])
def witness_u(d,im,first,second):
 root=next(r for r in d['templates'] if r['name']==d['roots'][0])
 _,j=imp(im(root['output']));_,j=ed(j,first);typed,_=ed(j,second)
 _,j=both(typed);_,j=both(j);_,j=both(j);u,_=both(j);return u
O1=witness_u(W,wi,27,28);O2=witness_u(C2,ci,22,23)
assert O1==wi(18676) and O2==ci(18676)
# Derive specialized implication from the actual output, not a field label.
q,H27=imp(si(SP['output']));assert t[q][0]=='Q' and t[t[q][1]]==('NUM',22)
H=t[q][2];assert H27==sub(H,22,27)
O27,C27=imp(H27);assert O27==sub(O2,22,27)==si(4047)
# Recover canonical C1 U9325 from X0Composition's entire ancestry.
j=xi(X['roots']['X0Composition_X17'])
for v in (19,20,21,22,23,24,25,26):
 _,j=ad(j,v)
 for _ in range(4 if v in (20,22) else 3 if v in (24,26) else 0):_,j=imp(j)
FUN_PREMISE,j=imp(j);CAN_OUTPUT=j;_,j=ed(j,27);_,j=ed(j,28);_,j=both(j);_,j=both(j);CU,_=both(j)
assert CU==xi(9325)
def fields(u):
 d40,j=ad(u,40);d41,j=ad(j,41);well,j=imp(j);ps,out=imp(j)
 d42,j=ed(out,42);d43,j=ed(j,43);ow,j=both(j);pt,un=both(j)
 return [d40,d41,well,ps,d42,d43,ow,pt,un],out
A,E1=fields(O1);B,E2=fields(O27)
assert A==[wi(j) for j in [7627,7630,7642,7436,12592,7654,12599,7457,12608]]
assert B==[si(j) for j in [6,10,167,1071,1075,1079,1094,1111,4023]]
assert [i for i in range(9) if A[i]!=B[i]]==[3,7]
D=lambda v:Q(2,I(R(1,2),R(v,2)))
assert [A[i] for i in [0,1,4,5]]==[D(v) for v in [40,41,42,43]]
def p_parts(p,support):
 d17,j=ad(p,17);sq=j;ds,j=ad(j,support);w,j=imp(j);ss,p0=imp(j)
 assert d17==D(17) and ds==D(support)
 return sq,w,ss,p0
a=p_parts(A[7],21);b=p_parts(B[7],20)
assert a[-1]==wi(7385) and b[-1]==si(1065)
assert p_parts(A[3],21)[-1]==a[-1] and p_parts(B[3],20)[-1]==b[-1]
assert sub(A[3],40,42)==A[7] and sub(B[3],40,42)==B[7]
def clauses(j):
 out=[]
 for _ in range(10):x,j=both(j);out.append(x)
 return out+[j]
AC,BC=clauses(a[-1]),clauses(b[-1])
SID=[6617,6649,6716,6756,6798,6875,6941,7015,7161,7244,7355]
TID=[297,329,396,436,478,555,621,695,841,924,1035]
assert AC==[wi(j)for j in SID] and BC==[si(j)for j in TID]
assert all(fv(j)=={1,17} for j in AC+BC)
wrap=lambda ps,out:Q(40,I(A[0],Q(41,I(A[1],I(A[2],I(ps,out))))))
MIX=wrap(B[3],E1)
assert O1==wrap(A[3],E1) and O27==wrap(B[3],E2) and MIX!=O27
# Smallest unprovided binder comparison, directly at output relation42.
body=t[b[0]][2];aligned_body=sub(body,20,21);aligned_q=Q(21,aligned_body)
assert sub(aligned_body,21,20)==body and 20 not in fv(aligned_q)
assert p_parts(A[7],21)[2]==b[2] # exact common Subset(17,42)
assert fv(aligned_q)==fv(b[0])=={1,17,42}
assert 20 not in labs(b[-1]) and 21 in labs(b[-1])
roots={'C1OldU':O1,'SpecializedC2OldU':O27,'SpecializedCanonicalU':C27,'CanonicalC1U':CU,'MixedU':MIX,'FixedC1Output':E1,'SpecializedOutput':E2,'C1PS':A[3],'SpecializedPS':B[3],'C1PT':A[7],'SpecializedPT':B[7],'C1P0':a[-1],'SpecializedP0':b[-1],'MissingReverseP0':I(a[-1],b[-1]),'MissingPT':I(A[7],B[7]),'MissingOldU':I(O1,O27),'ReverseSupportSourceQ21':aligned_q,'ReverseSupportTargetQ20':b[0],'MissingReverseSupport':I(aligned_q,b[0])}
for k,(ac,bc)in enumerate(zip(AC,BC)):roots['MissingReverseGamma'+str(k)]=I(ac,bc)
# Read accepted objects and bind their actual formula endpoints. No native replay.
accepted={}
for key,file,expected in [('full_PS','q-old-side-full-ps-accepted-20261115.json',I(B[3],A[3])),('input_guard_lift','q-old-side-input-p-guard-lift-accepted-20261115.json',I(O1,MIX)),('reverse_gamma4','q-old-side-output-pt-gamma4-reverse-accepted-20261115.json',I(AC[4],BC[4]))]:
 r=load('review/'+file);path=r['certificate'];d=load(path,r['certificate_sha256']);im=importer(d)
 endpoint=d.get('output')
 if endpoint is None:endpoint=next(x for x in d['templates'] if x['name']==d['roots'][0])['output']
 assert im(endpoint)==expected
 accepted[key]={'acceptance':'review/'+file,'certificate':path,'sha256':r['certificate_sha256'],'exact_endpoint_matches':True,'native_replayed_now':False}
HFILE=E+'native-whole-c2-u-free27-application-linked-certificate.json'
hc=load(HFILE,'42ff49e32c11a09e29d0916410d9d0b4c4973ee4e4c45b539450c164029e1ea9');assert importer(hc)(hc['output'])==I(O27,C27)
hr=load('lanes/champion-lean-build/native49-whole-u-free27-application-independent-check.json','4633543d05eca2592e3aee5a8407863c92deda8d61e8627a615735e8271b1cab');assert hr['certificate_sha256']==inputs[HFILE]['sha256']
accepted['H27']={'certificate':HFILE,'sha256':inputs[HFILE]['sha256'],'recorded_status':hr['status'],'native_replayed_now':False}
# Scope-limited filesystem inventory. Compare exported output formulas, never names alone.
scanned=[];hits={k:[] for k in ['MissingPT','MissingReverseP0','MissingReverseSupport']+['MissingReverseGamma'+str(i) for i in range(11)]}
for parent in [M,K,E]:
 for p in sorted((ROOT/parent).glob('native-old-side-*-certificate.json')):
  path=p.relative_to(ROOT).as_posix();d=load(path);im=importer(d)
  exports=([(d.get('export','linked_output'),d['output'])] if 'output'in d else [(r['name'],r['output']) for r in d.get('templates',[]) if r['name'] in d.get('roots',[])])
  for name,j in exports:
   f=im(j)
   for key in hits:
    if f==roots[key]:hits[key].append({'path':path,'export':name})
  scanned.append(path)
assert hits['MissingReverseGamma4'] and all(not v for k,v in hits.items() if k!='MissingReverseGamma4')
# The enclosing C1 stage is a separate same-witness construction.
pc=load(K+'native-c1-partial-canonical-same-witness-linked-certificate.json','7469e9f8642fec4f0ffbef9eec5d306eb18c22f73e5b283ddab354ac1af3d4df')
prem,partial=imp(importer(pc)(pc['output']))
assert prem==And(xi(284),xi(8258))
def witness_fields(w):
 d27,j=ed(w,27);d28,j=ed(j,28);well,j=both(j);p,j=both(j);u,j=both(j);fun,comp=both(j)
 return [d27,d28,well,p,u,fun,comp]
pf,cf=witness_fields(partial),witness_fields(CAN_OUTPUT)
assert pf==[xi(589),xi(594),xi(2210),wi(7415),O1,xi(9385),xi(9402)]
assert cf==[xi(589),xi(594),xi(2210),xi(7079),CU,xi(9385),xi(9402)]
assert [i for i in range(7) if pf[i]!=cf[i]]==[3,4]
assert FUN_PREMISE==And(xi(8258),xi(8317))
wp=load(E+'native-c1-whole-p-linked-certificate.json','0540d0b66f2590629bba771531cd394f490d1a71f3514239ccfa58d2356c7886')
assert importer(wp)(wp['output'])==I(pf[3],cf[3])
roots.update({'C1PartialSameWitness':partial,'C1CanonicalSameWitness':CAN_OUTPUT,'C1CanonicalComposition9457':xi(X['roots']['X0Composition_X17']),'C1ActualPartialPremise':prem,'C1FinalFunPremise':FUN_PREMISE,'C1WholePAvailable':I(pf[3],cf[3]),'C1UFieldRequired':I(O1,CU)})
c1_receipts=[]
for parent in [M,K,E]:
 for name in ['*c1*whole*p*independent*check.json','*c1*partial*same*witness*independent*check.json']:
  for path in (ROOT/parent).glob(name):
   d=load(path.relative_to(ROOT).as_posix());c1_receipts.append({'path':path.relative_to(ROOT).as_posix(),'status':d.get('status'),'certificate_sha256':d.get('certificate_sha256')})

# Preserve full formulas as a compact reachable DAG only, without imported proof syntax.
saved=[];index={}
def save(j):
 if j in index:return index[j]
 r=t[j];row=list(r) if r[0]=='NUM' else [r[0],save(r[1]),save(r[2])]
 index[j]=len(saved);saved.append(row);return index[j]
formulas={'format':'source-only-old-side-obligation-formulas-v1','terms':saved,'roots':{k:save(j) for k,j in roots.items()},'note':'Syntax only. No formula in this file is asserted as proved.'}
latest=load('review/checkpoint-20261119T030506Z-q-input-and-output-p-complete.json','9d7484eb4f7047cf7a8c59042c7d388c978c562d128d8dcdcacb2848707371e2')
for file,pin in [('old-side-u-current-source-manifest-v4.json','5dc099551700950763d9968252c9a35aae906094a5b9e3ca7ce5705aa75056ce'),('old-side-u-current-source-intake-v3.json','e010601d57fdcd73ce3fa4dd556e5835cfb06c8984f5ab3914f003ce39fa0371')]:load(M+file,pin)
report={'status':'SOURCE_ONLY_OLD_SIDE_FRONTIER_RECONSTRUCTED','reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'inputs':inputs,'ancestry':{'C1_old_U':'root c1Coordinates_emptySourceHasTypedUCompositionWitnessFixed; implication consequent; ExD27; ExD28 first typed payload; three And right projections; And left = 18676','C2_old_U':'same full C2 witness path at ExD22/23 = 18676; specialize22->27 from whole specialization output = 4047','canonical_C1_U':'X0Composition_X17 through AllD19..26 and required antecedents, consequent, ExD27/28 and typed And projections = 9325','old_U_fields':['D40','D41','Well40_41','PS','D42','D43','Well42_43','PT','Union'],'only_unequal_field_indices':[3,7]},'required_chain':['C1OldU -> MixedU: accepted input contravariance','MixedU -> SpecializedC2OldU: missing output PT and same-witness lift','SpecializedC2OldU -> SpecializedCanonicalU: accepted H27','SpecializedCanonicalU -> aligned intermediate U -> CanonicalC1U: separate active canonical chain; not validated by this source inventory'],'accepted_exact_endpoints':accepted,'reverse_clauses':[{'index':i,'C1_source':s,'specialized_target':z,'free':[1,17],'status':'accepted exact component'if i==4 else'not found among scoped actual exports'}for i,(s,z)in enumerate(zip(SID,TID))],'missing_output_PT':{'source':7457,'target':1111,'free':[1,42],'binders_source':[17,21],'binders_target':[17,20],'matrix_direction':[7385,1065],'later_lift':'Retain Union, output Well, D43/D42 and same Ex43/42 witnesses, then fixed input guards and PS1071.'},'smallest_next_source_arrow':{'name':'MissingReverseSupport','formula':'Q21(S(B,20,21)) -> Q20(B), where B is the literal Q20 body of specialized outputPT1111 after Q17/D17','free':[1,17,42],'changed_binder_count':1,'capture_events':0,'body':'D20 -> Well17_20 -> Subset17_42 -> specializedP0_1065','unmodified_matrix':1065,'bound21_in_matrix_preserved':True,'source_only_not_a_native_rule':True,'existing_forward_alpha_is_opposite':True,'concurrent_substantive_leaf':'ReverseGamma0: C1_6617 -> specialized297, preserving positive App filter; Gamma1 uses its negation.'},'export_scan':{'paths':scanned,'hits':hits,'scope':'Only actual roots of native-old-side-*-certificate.json in three historical lanes; not an exhaustive search of internal proof rows or all workspace syntax.'},'bounds':{'seconds':time.monotonic()-START,'formula_terms':len(saved),'shared_analysis_terms':len(t),'native_replays':0},'scope':'No proof generated or new acceptance. No complete U, C1, X0, calculus, machine or kernel claim.'}
report['enclosing_C1']={'partial_same_witness_certificate':inputs[K+'native-c1-partial-canonical-same-witness-linked-certificate.json'],'whole_P_certificate':inputs[E+'native-c1-whole-p-linked-certificate.json'],'historical_receipts_found':c1_receipts,'actual_partial_premise':'EmptyClass284 AND Fun8258','canonical_final_fun_premise':'Fun8258 AND Fun8317','same_output_fields':[589,594,2210,9385,9402],'field_arrows':[[7415,7079],[18676,9325]],'whole_P_exact_endpoint_checked':True,'U_field_still_requires_old_side_chain':True,'remaining_structural_work':'Consume exact wholeP and U field arrows under unchanged Ex27/Ex28; restore all eight typed outer binders19..26 and exact Fun8258 AND Fun8317 premise. Partial premise also retains EmptyClass284. No complete C1 theorem follows from U alone.'}
assert time.monotonic()-START<15 and len(saved)<50000
for name,d in [('source-formulas-v3.json',formulas),('source-intake-v3.json',report)]:
 raw=(json.dumps(d,indent=2)+'\n').encode();assert len(raw)<3*1048576
 with (OUT/name).open('xb') as f:f.write(raw)
 print(name,hashlib.sha256(raw).hexdigest(),len(raw))
print(json.dumps(report['bounds']))
