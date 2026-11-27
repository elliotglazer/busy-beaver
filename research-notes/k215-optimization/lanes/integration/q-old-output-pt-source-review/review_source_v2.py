"""Independent raw-source review. No producer modules, native replay, or proofs."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import hashlib,json,time,copy
HERE=Path(__file__).resolve().parent;W=HERE.parents[2];START=time.monotonic()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
inputs={}
def load(path,pin):
 p=W/path;raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
 c=json.loads(raw);assert len(c.get('terms',[]))<50000
 inputs[path]={'sha256':pin,'bytes':len(raw),'terms':len(c.get('terms',[]))};return c
def budget():assert time.monotonic()-START<24.5
K='lanes/k-schema/viable-alternative/';E='lanes/equality-seed/full-q-n-calculus/';S='lanes/integration/q-old-side-next-source-intake/'
a=load(K+'native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86')
b=load(K+'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad')
c=load(E+'native-whole-c2-u-specialization22-to27-linked-certificate.json','aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6')
intake=load(S+'source-intake-v3.json','874ba94307ae81c4c294e9873ffbf4b2ea46f65d1c206a4604ec2790a3945890')
saved=load(S+'source-formulas-v3.json','cf6b8eacddc6bdc9f00dc734bf31281aeb9bd4b113b0f21824250e97fbfc8571')
accepted=load('review/q-old-side-output-pt-gamma4-reverse-accepted-20261115.json','492736c6961b6b8e90c65247257b60e1bf881741c0e3fd9281ce1a2d52ffd589')
g4=load(K+'native-old-side-output-pt-gamma4-reverse-certificate.json','c7dabcf3d5f0b3c190b3c19ce77b9785fc97728ebb76f909ca2254e01a112bb7')
t=[];pool={}
def mk(*r):
 if r not in pool:pool[r]=len(t);t.append(r)
 return pool[r]
def reader(doc):
 @lru_cache(None)
 def get(j):
  row=doc['terms'][j]
  if row[0]=='NUM':assert len(row)==2 and type(row[1])is int;return mk(*row)
  assert row[0]in('R','I','Q') and len(row)==3
  return mk(row[0],get(row[1]),get(row[2]))
 return get
ar,br,cr,sr,gr=map(reader,[a,b,c,saved,g4]);N=lambda n:mk('NUM',n);I=lambda x,y:mk('I',x,y);Q=lambda n,x:mk('Q',N(n),x);R=lambda x,y:mk('R',N(x),N(y));F=N(1)
NEG=lambda x:I(x,F);AND=lambda x,y:NEG(I(x,NEG(y)));IFF=lambda x,y:AND(I(x,y),I(y,x));EX=lambda n,x:NEG(Q(n,NEG(x)))
def im(j):assert t[j][0]=='I';return t[j][1:]
def neg(j):x,f=im(j);assert f==F;return x
def both(j):x,y=im(neg(j));return x,neg(y)
def iff(j):x,y=both(j);u,v=im(x);assert im(y)==(v,u);return u,v
def num(j):assert t[j][0]=='NUM';return t[j][1]
def atom(j):assert t[j][0]=='R';return tuple(num(x)for x in t[j][1:])
def q(j):assert t[j][0]=='Q';return num(t[j][1]),t[j][2]
def ex(j):n,b=q(neg(j));return n,neg(b)
def dom(j,n=None):
 probe,b=q(j);x,y=im(b);assert atom(x)==(1,probe);v,z=atom(y);assert z==probe==2 and v!=2
 if n is not None:assert v==n
 return v
def alld(j,n=None):v,b=q(j);d,x=im(b);dom(d,v);assert n is None or v==n;return v,d,x
def exd(j,n=None):v,b=ex(j);d,x=both(b);dom(d,v);assert n is None or v==n;return v,d,x
D=lambda v:Q(2,I(R(1,2),R(v,2)));AD=lambda v,b:Q(v,I(D(v),b));ED=lambda v,b:EX(v,AND(D(v),b))
@lru_cache(None)
def fv(j):
 r=t[j]
 if r[0]=='NUM':return frozenset()
 if r[0]=='R':return frozenset(atom(j))
 if r[0]=='I':return fv(r[1])|fv(r[2])
 return fv(r[2])-{num(r[1])}
@lru_cache(None)
def labels(j):
 r=t[j]
 if r[0]=='NUM':return frozenset()
 if r[0]=='R':return frozenset(atom(j))
 if r[0]=='I':return labels(r[1])|labels(r[2])
 return labels(r[2])|{num(r[1])}
@lru_cache(None)
def sub(j,x,y):
 if x==y or x not in fv(j):return j
 r=t[j]
 if r[0]=='R':return R(*(y if z==x else z for z in atom(j)))
 if r[0]=='I':return I(sub(r[1],x,y),sub(r[2],x,y))
 n,b=q(j)
 if n==x:return j
 if n==y:
  z=max(labels(b)|{x,y})+1;b=sub(b,n,z);n=z
 return Q(n,sub(b,x,y))
NB=lambda x,y:AND(Q(100,IFF(R(x,100),R(y,100))),Q(100,IFF(R(100,x),R(100,y))))
SING=lambda x,s:AD(10,IFF(R(s,10),NB(10,x)))
DOUBLE=lambda x,y,s:AD(10,IFF(R(s,10),I(NEG(NB(10,x)),NB(10,y))))
PAIR=lambda x,y,p:ED(8,ED(9,AND(SING(x,8),AND(DOUBLE(x,y,9),DOUBLE(8,9,p)))))
APP=lambda row,x,y:ED(5,AND(R(row,5),PAIR(x,y,5)))
WELL=lambda row,support:AD(5,AD(6,AD(7,I(AND(R(row,5),PAIR(6,7,5)),AND(R(support,6),R(support,7))))))
SUBSET=lambda u,v:AD(6,AD(7,I(APP(u,6,7),APP(v,6,7))))
def nb(j):
 x,y=both(j);p,z=q(x);u,v=iff(z);a,k=atom(u);b,l=atom(v);assert p==k==l==100 and j==NB(a,b);return a,b
def app(j):
 p,_,b=exd(j,5);r,pr=both(b);row,k=atom(r);assert k==p
 _,_,pr=exd(pr,8);_,_,pr=exd(pr,9);sng,rest=both(pr);dbl,_=both(rest)
 _,_,sng=alld(sng,10);lhs,rhs=iff(sng);assert atom(lhs)==(8,10);k,x=nb(rhs);assert k==10
 _,_,dbl=alld(dbl,10);lhs,rhs=iff(dbl);assert atom(lhs)==(9,10);_,rhs=im(rhs);k,y=nb(rhs);assert k==10
 assert j==APP(row,x,y);return row,x,y
def well(j):
 _,_,z=alld(j,5);_,_,z=alld(z,6);_,_,z=alld(z,7);ant,con=im(z);r,_=both(ant);row,k=atom(r);assert k==5
 x,y=both(con);support,k=atom(x);assert k==6 and atom(y)==(support,7)and j==WELL(row,support);return row,support
@lru_cache(None)
def formula(j):
 for tag,fn in [('App',app),('Nb',nb),('Well',well)]:
  try:return [tag,*fn(j)]
  except(AssertionError,IndexError,ValueError):pass
 try:return ['D',dom(j)]
 except(AssertionError,IndexError,ValueError):pass
 for tag,fn in [('ForallD',alld),('ExistsD',exd)]:
  try:v,d,z=fn(j);return [tag,v,formula(z)]
  except(AssertionError,IndexError,ValueError):pass
 try:x,y=iff(j);return ['Iff',formula(x),formula(y)]
 except(AssertionError,IndexError,ValueError):pass
 try:x,y=both(j);return ['And',formula(x),formula(y)]
 except(AssertionError,IndexError,ValueError):pass
 try:return ['Not',formula(neg(j))]
 except(AssertionError,IndexError,ValueError):pass
 if t[j][0]=='I':x,y=im(j);return ['Implies',formula(x),formula(y)]
 if t[j][0]=='Q':v,z=q(j);return ['Forall',v,formula(z)]
 if t[j][0]=='R':return ['R',*atom(j)]
 return ['Num',num(j)]
def native_root(doc,get):
 assert len(doc['roots'])==1
 items=[r for r in doc['templates']if r['name']==doc['roots'][0]];assert len(items)==1
 return get(items[0]['output'])
def recover_u(doc,get,n,m):
 _,j=im(native_root(doc,get));v,j=ex(j);assert v==n;_,j=both(j);v,j=ex(j);assert v==m;j,_=both(j)
 for k in range(3):_,j=both(j)
 u,_=both(j);return u
old=recover_u(a,ar,27,28);old2=recover_u(b,br,22,23);assert old==ar(18676)and old2==br(18676)
general,special=im(cr(c['output']));v,h=q(general);assert v==22 and special==sub(h,22,27)
spec,canonical=im(special);assert spec==sub(old2,22,27)==cr(4047)
def fields(j):
 _,d40,j=alld(j,40);_,d41,j=alld(j,41);w,j=im(j);ps,j=im(j);_,d42,j=exd(j,42);_,d43,j=exd(j,43);ow,j=both(j);pt,un=both(j)
 return [d40,d41,w,ps,d42,d43,ow,pt,un]
f1,f2=map(fields,[old,spec]);assert [k for k in range(9)if f1[k]!=f2[k]]==[3,7]
assert f1[7]==ar(7457)and f2[7]==cr(1111)
def pbody(j,support):
 _,_,j=alld(j,17);_,_,j=alld(j,support);w,j=im(j);ss,p0=im(j);assert w==WELL(17,support) and ss==SUBSET(17,42)
 return p0,w,ss
p1,w1,ss1=pbody(f1[7],21);p2,w2,ss2=pbody(f2[7],20);assert p1==ar(7385)and p2==cr(1065)
def clauses(j):
 out=[]
 for k in range(10):a,j=both(j);out.append(a)
 return out+[j]
ca,cb=map(clauses,[p1,p2]);SIDS=[6617,6649,6716,6756,6798,6875,6941,7015,7161,7244,7355];TIDS=[297,329,396,436,478,555,621,695,841,924,1035]
assert ca==[ar(i)for i in SIDS]and cb==[cr(i)for i in TIDS]
assert all(fv(j)=={1,17}for j in ca+cb)
assert sr(saved['roots']['C1OldU'])==old and sr(saved['roots']['SpecializedC2OldU'])==spec
assert sr(saved['roots']['C1P0'])==p1 and sr(saved['roots']['SpecializedP0'])==p2
assert sr(saved['roots']['MissingPT'])==I(f1[7],f2[7])and sr(saved['roots']['MissingReverseP0'])==I(p1,p2)
for k in range(11):
 assert sr(saved['roots']['MissingReverseGamma'+str(k)])==I(ca[k],cb[k])
 entry=intake['reverse_clauses'][k];assert entry['index']==k and entry['C1_source']==SIDS[k] and entry['specialized_target']==TIDS[k]and entry['free']==[1,17]
assert native_root(g4,gr)==I(ca[4],cb[4])
assert accepted['certificate']==K+'native-old-side-output-pt-gamma4-reverse-certificate.json'and accepted['certificate_sha256']==inputs[accepted['certificate']]['sha256']and accepted['status']=='ACCEPTED_INDEPENDENT_FINITE_NATIVE_COMPONENT'

# Rebuild all complete clauses from explicit raw definitions, not from intake names.
def packet(row,support,tail):return ED(row,ED(support,AND(WELL(row,support),AD(6,AD(7,IFF(APP(row,6,7),AND(APP(17,6,7),tail)))))))
def rp(row,support,b):return AD(row,AD(support,I(WELL(row,support),b)))
def gammas(side):
 r,s,u,v,out,os=(20,12,22,31,27,28)if side=='source'else(12,21,3,14,22,23)
 aa=APP(r,6,7);bb=APP(u,6,7);simple=lambda z:rp(r,s,packet(out,os,z));two=lambda z:rp(r,s,rp(u,v,packet(out,os,z)))
 obj=14 if side=='source'else 28
 ra,sa,rb,sb=(24,32,26,3)if side=='source'else(24,25,26,27)
 return [simple(aa),simple(NEG(aa)),two(I(NEG(aa),bb)),two(AND(aa,bb)),packet(out,os,NB(6,7)),AD(obj,AD(29,packet(out,os,NEG(AND(NB(6,obj),NB(7,29)))))),simple(APP(r,6,6)),simple(APP(r,7,7)),two(AND(NB(6,7),ED(30,AND(APP(r,30,30),APP(u,30,7))))),two(AND(NB(6,7),ED(30,AND(APP(r,30,30),APP(u,6,30))))),rp(ra,sa,rp(rb,sb,packet(out,os,AND(NB(6,7),ED(30,AND(APP(ra,6,30),APP(rb,6,30)))))))]
assert gammas('source')==ca and gammas('target')==cb
# Freshness and substitutions apply only to selected lexical bodies.
_,_,inner_outer=alld(ca[0],20);_,_,guarded=alld(inner_outer,12);guard,oldpacket=im(guarded);assert guard==WELL(20,12)
_,_,innerold=exd(oldpacket,27);_,body28=ex(innerold)
assert 23 not in labels(body28)
innernew=EX(23,sub(body28,28,23));fil=AD(6,AD(7,IFF(APP(27,6,7),AND(APP(17,6,7),APP(20,6,7)))))
assert innerold==ED(28,AND(WELL(27,28),fil)) and innernew==ED(23,AND(WELL(27,23),fil))
assert fv(innerold)==fv(innernew)=={1,17,20,27}
halfpacket=ED(27,innernew);_,body27=ex(halfpacket);assert 22 not in labels(body27)
newpacket=EX(22,sub(body27,27,22));assert newpacket==packet(22,23,APP(20,6,7))
supportold=AD(12,I(WELL(20,12),newpacket));_,body12=q(supportold);assert 21 not in labels(body12)
supportnew=Q(21,sub(body12,12,21));assert supportnew==AD(21,I(WELL(20,21),newpacket))
outerold=AD(20,supportnew);_,body20=q(outerold);assert 12 not in labels(body20)
outernew=Q(12,sub(body20,20,12));assert outernew==cb[0]
roots={'C1OldU':old,'SpecializedC2OldU':spec,'C1PT7457':f1[7],'SpecializedPT1111':f2[7],'C1P0_7385':p1,'SpecializedP0_1065':p2,'MissingReverseP0':I(p1,p2),'Gamma0FilterFixed27_20':fil,'Gamma0SourceParameterGuard':guard,'Gamma0SourceOutputDomain':D(28),'Gamma0TargetOutputDomain':D(23),'Gamma0SourceOutputWell':WELL(27,28),'Gamma0TargetOutputWell':WELL(27,23),'Gamma0Stage1Source':innerold,'Gamma0Stage1Target':innernew,'Gamma0Stage1RequiredArrow':I(innerold,innernew),'Gamma0Stage2Source':halfpacket,'Gamma0Stage2Target':newpacket,'Gamma0Stage2RequiredArrow':I(halfpacket,newpacket),'Gamma0Stage3Source':supportold,'Gamma0Stage3Target':supportnew,'Gamma0Stage3RequiredArrow':I(supportold,supportnew),'Gamma0Stage4Source':outerold,'Gamma0Stage4Target':outernew,'Gamma0Stage4RequiredArrow':I(outerold,outernew)}
for k in range(11):roots.update({f'Gamma{k}Source':ca[k],f'Gamma{k}Target':cb[k],f'Gamma{k}RequiredArrow':I(ca[k],cb[k])})
# Check entire raw source contracts. The negative controls test only source fidelity.
def equal(x,y):assert x==y
negative=[]
def reject(name,fn):
 try:fn()
 except(AssertionError,KeyError,ValueError,IndexError):negative.append(name)
 else:raise AssertionError('source corruption accepted '+name)
reject('reverse arrow direction exchanged',lambda:equal(I(cb[0],ca[0]),I(ca[0],cb[0])))
reject('Gamma0 source App filter dropped',lambda:equal(fil,AD(6,AD(7,IFF(APP(27,6,7),APP(20,6,7))))))
wrong_filter=AD(6,AD(7,IFF(APP(27,6,7),AND(APP(27,6,7),APP(20,6,7)))))
reject('Gamma0 source App uses output row',lambda:equal(fil,wrong_filter))
reject('Gamma0 positive parameter replaced by negation',lambda:equal(ca[0],ca[1]))
reject('Gamma0 typed output domain dropped',lambda:equal(innerold,EX(28,AND(WELL(27,28),fil))))
reject('Gamma0 output Well dropped',lambda:equal(innerold,ED(28,fil)))
reject('Gamma0 parameter Well dropped',lambda:equal(ca[0],AD(20,AD(12,oldpacket))))
reject('Gamma0 witness support captures row',lambda:equal(innernew,EX(27,sub(body28,28,27))))
reject('Gamma0 parameter support captures row',lambda:equal(supportnew,Q(20,sub(body12,12,20))))
reject('Gamma2 union replaced by intersection',lambda:equal(ca[2],ca[3]))
reject('Gamma9 x-z edge replaced by z-y edge',lambda:equal(ca[9],ca[8]))
reject('Gamma5 object parameters given relation-Well guard',lambda:equal(ca[5],rp(14,29,packet(27,28,NEG(AND(NB(6,14),NB(7,29)))))))
reject('Gamma4 supplier orientation exchanged',lambda:equal(native_root(g4,gr),I(cb[4],ca[4])))
reject('P0 conjunct order exchanged',lambda:equal(clauses(p1),[ca[1],ca[0]]+ca[2:]))
reject('output PT replaced by input PS',lambda:equal(f1[7],f1[3]))
reject('two-sided neighborhood column half dropped',lambda:equal(NB(6,7),both(NB(6,7))[0]))
# Canonical compact DAG export of source formulas and required, unproved arrows.
export=[];emap={}
def emit(j):
 if j in emap:return emap[j]
 r=t[j];v=list(r)if r[0]=='NUM'else[r[0],emit(r[1]),emit(r[2])]
 emap[j]=len(export);export.append(v);return emap[j]
eroots={name:emit(j)for name,j in roots.items()}
formulas={'format':'independent-old-output-pt-required-source-formulas-v1','terms':export,'roots':eroots,'note':'Required arrows are source obligations, not proofs. No global renaming was used.'}
raw=(json.dumps(formulas,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(export)<50000
fp=HERE/'required-formulas.json';fp.open('xb').write(raw)
# Explicit lexical roles record re-used labels without conflating scopes.
sp=[[(20,12)],[(20,12)],[(20,12),(22,31)],[(20,12),(22,31)],[],[],[(20,12)],[(20,12)],[(20,12),(22,31)],[(20,12),(22,31)],[(24,32),(26,3)]]
tp=[[(12,21)],[(12,21)],[(12,21),(3,14)],[(12,21),(3,14)],[],[],[(12,21)],[(12,21)],[(12,21),(3,14)],[(12,21),(3,14)],[(24,25),(26,27)]]
clauses_report=[]
for k in range(11):
 clauses_report.append({'index':k,'source_position':SIDS[k],'target_position':TIDS[k],'required_arrow_root':eroots[f'Gamma{k}RequiredArrow'],'free_labels':[1,17],'source_relation_parameters':sp[k],'target_relation_parameters':tp[k],'object_parameters_source':[14,29]if k==5 else[],'object_parameters_target':[28,29]if k==5 else[],'source_witnesses':[27,28],'target_witnesses':[22,23],'filter_member_binders':[6,7],'filter_inner_witness':30 if k>=8 else None,'source_grammar':formula(ca[k]),'target_grammar':formula(cb[k]),'accepted_exact_supplier':accepted['certificate']if k==4 else None})
stages=[]
for k,(x,y,new,body)in enumerate([(innerold,innernew,23,body28),(halfpacket,newpacket,22,body27),(supportold,supportnew,21,body12),(outerold,outernew,12,body20)],1):
 stages.append({'index':k,'source':eroots[f'Gamma0Stage{k}Source'],'target':eroots[f'Gamma0Stage{k}Target'],'required_arrow':eroots[f'Gamma0Stage{k}RequiredArrow'],'free_labels':sorted(fv(x)),'fresh_target_label':new,'source_body_all_labels':sorted(labels(body)),'fresh_target_absent_from_body':new not in labels(body),'native_proof_supplied':False})
prior=json.loads((HERE/'grammar-inspection.json').read_bytes())
report={'status':'INDEPENDENT_OLD_OUTPUT_PT_SOURCE_REVIEW_PASS','utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(Path(__file__)),'inputs':inputs,'required_formulas':{'path':fp.name,'sha256':sha(fp),'bytes':len(raw),'terms':len(export)},'raw_ancestry':{'C1':'actual sole full-coordinate template output, implication consequent, existential27, existential28 typed payload, three right conjunction projections then left U18676','C2':'actual sole full-coordinate template output, same existential22/23 ancestry to U18676, literal capture-safe S(22,27) from specialization output to U4047','changed_field_indices':[3,7],'output_PT_positions':[7457,1111],'P0_positions':[7385,1065],'PT_free_labels':[1,42],'P0_free_labels':[1,17]},'clause_count':11,'clauses':clauses_report,'Gamma4_supplier':{'path':accepted['certificate'],'sha256':accepted['certificate_sha256'],'export':g4['roots'][0],'acceptance_path':'review/q-old-side-output-pt-gamma4-reverse-accepted-20261115.json','acceptance_sha256':inputs['review/q-old-side-output-pt-gamma4-reverse-accepted-20261115.json']['sha256'],'actual_output_is_exact_arrow':True,'native_replayed_now':False,'historical_acceptance_scope':accepted['scope']},'Gamma0_smallest_useful_stage':{'selected_stage':1,'meaning':'ExD28(Well(27,28) AND F(27,20)) -> ExD23(Well(27,23) AND F(27,20))','F':'AllD6 AllD7 (App(27,6,7) IFF (App(17,6,7) AND App(20,6,7)))','fixed_parameter_Well_guard':'Well(20,12), retained when lifting under the actual parameter context','same_filter_both_sides':True,'free_labels':[1,17,20,27],'lexical_witness_support_change':[28,23],'sequence':stages,'lifting_obligations':'Stage1 is lifted under D27 and Exists27, then Stage2 under Well20,12 and parameter domains; Stage3 under D20 and All20. Those lifts require actual native proofs.'},'expanded_definition_conventions':{'D(v)':'All2 (R(1,2) -> R(v,2))','Nb(x,y)':'(All100 (R(x,100) IFF R(y,100))) AND (All100 (R(100,x) IFF R(100,y)))','App':'ExistsD5 (R(row,5) AND Pair(x,y,5)); Pair uses ExistsD8, ExistsD9; each singleton/doubleton membership binder is AllD10. All Nb probes are100.','Well':'AllD5 AllD6 AllD7 ((R(row,5) AND Pair(6,7,5)) -> (R(support,6) AND R(support,7)))','Subset':'AllD6 AllD7 (App(row,6,7) -> App(ambient,6,7))','ambient_output_row':42,'false':'NUM1; free-label calculation only counts relational occurrences'},'negative_controls':negative,'native_replays':0,'proof_generation':False,'bounds':{'current_seconds':time.monotonic()-START,'prior_success_seconds':prior['seconds'],'failed_attempt_wall_upper_bound':2.45,'working_terms':len(t),'formula_terms':len(export)},'scope':'Independent exact source and lexical reconstruction only. The historical Gamma4 acceptance is identified, not newly replayed. No other absence-of-proof assertion, proof generation, global variable renaming, full P0/PT/U, machine, theory or kernel claim.'}
report['bounds']['aggregate_analysis_seconds_upper_bound']=report['bounds']['current_seconds']+report['bounds']['prior_success_seconds']+2.45
budget();assert report['bounds']['aggregate_analysis_seconds_upper_bound']<25 and len(t)<50000
rr=(json.dumps(report,indent=2)+'\n').encode();assert len(rr)<3*1048576
(HERE/'source-review.json').open('xb').write(rr)
print(json.dumps({'status':report['status'],'reviewer_sha256':report['reviewer_sha256'],'receipt_sha256':sha(HERE/'source-review.json'),'formulas':report['required_formulas'],'negative_controls':len(negative),'bounds':report['bounds']},indent=2))
