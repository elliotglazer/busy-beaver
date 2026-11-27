"""Independent source and finite native review of canonical U Union."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
from collections import Counter
import ast,copy,hashlib,json,time
OWN=Path(__file__).resolve().parent;W=OWN.parents[2];K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';E=W/'lanes/equality-seed/full-q-n-calculus';START=time.monotonic()
CP='4f2242beb17eeee313600b7d87a9b8e4ea057bad766a9efe2db96d7ba418c1d7';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';UP='ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7';DP='d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(E/'native-canonical-u-union-certificate.json',CP);P=load(K/'native-neighborhood-probe-change-certificate.json',PP);U=load(E/'native-canonical-u-existsupport4097-to32-linked-certificate.json',UP);D0=load(E/'native-canonical-u-four-domain-arrows-certificate.json',DP);X=load(K/'x0-full-definition-block-v1.json',XP)
# Only the accepted source reconstruction prefix, stopping before proof parents/replay.
sp=M/'check-canonical-u-four-domain-arrows-independent.py';SP='3cb1c9c92b27a792834b453b6e393803b8d469b374efb4be99ef538e4a2ce997';assert hashlib.sha256(sp.read_bytes()).hexdigest()==SP
text=sp.read_text(encoding='utf-8-sig');assert text.count('\nPINS=')==1;e={'__file__':str(sp)};exec(compile(text.split('\nPINS=')[0],str(sp),'exec'),e)
ts=e['ts'];mk=e['mk'];it=e['it'];fv=e['fv'];im=e['imp'];both=e['both'];ad=e['ad'];ex_given=e['ex'];F=e['F'];N=e['N'];I=e['I'];Q=e['Q']
oldU=e['oldU'];newU=e['newU'];old=e['old'];new=e['new'];A=old[8];B=new[8]
assert oldU==it(U,U['definitions']['OutputWholeU'])and newU==it(X,9325)and B==it(X,9301)
assert old==[it(D0,j)for j in D0['definitions']['old_fields']]and new==[it(X,j)for j in(723,728,3209,8084,1006,1011,4246,9292,9301)]
assert A!=B and fv(A)==fv(B)=={1,27,29,31}
# Independently traverse the entire actual C1 occurrence, not a free-standing U definition.
j=it(X,X['roots']['X0Composition_X17'])
for n,cnt in((19,0),(20,4),(21,0),(22,4),(23,0),(24,3),(25,0),(26,3)):
 _,j=ad(j,n)
 for _ in range(cnt):_,j=im(j)
_,out=im(j);_,j=both(ex_given(out,27));_,j=both(ex_given(j,28));_,j=both(j);_,j=both(j);actualU,_=both(j);assert actualU==newU
def fields(j):
 dr,j=ad(j,29);ds,j=ad(j,30);ws,j=im(j);ps,j=im(j);dt,j=both(ex_given(j,31));du,j=both(ex_given(j,32));wt,j=both(j);pt,un=both(j);return[dr,ds,ws,ps,dt,du,wt,pt,un]
assert fields(oldU)==old and fields(newU)==new
# Independent macro reconstruction and shape readers keep argument roles visible.
R=lambda a,b:mk('R',N(a),N(b));Neg=lambda a:I(a,F);And=lambda a,b:Neg(I(a,Neg(b)));Or=lambda a,b:I(Neg(a),b);Iff=lambda a,b:And(I(a,b),I(b,a));Ex=lambda a,b:Neg(Q(a,Neg(b)))
def qall(j):assert ts[j][0]=='Q'and ts[ts[j][1]][0]=='NUM';return ts[ts[j][1]][1],ts[j][2]
def ex(j):q,z=im(j);assert z==F;n,a=qall(q);a,z=im(a);assert z==F;return n,a
def Nb(a,b,probe=4096):return And(Q(probe,Iff(R(a,probe),R(b,probe))),Q(probe,Iff(R(probe,a),R(probe,b))))
def D(a,d):v=19+d;return Q(v,I(R(1,v),R(a,v)))
def AD(d,f):v=19+d;return Q(v,I(D(v,d+1),f(v,d+1)))
def ED(d,f):v=19+d;return Ex(v,And(D(v,d+1),f(v,d+1)))
def Sing(x,s,d):return AD(d,lambda v,e:Iff(R(s,v),Nb(v,x)))
def Dbl(x,y,s,d):return AD(d,lambda v,e:Iff(R(s,v),Or(Nb(v,x),Nb(v,y))))
def Pair(x,y,p,d):return ED(d,lambda s,e:ED(e,lambda t,f:And(Sing(x,s,f),And(Dbl(x,y,t,f),Dbl(s,t,p,f)))))
def App(row,x,y,d):return ED(d,lambda p,e:And(R(row,p),Pair(x,y,p,e)))
expected=AD(14,lambda x,d:AD(d,lambda y,e:Iff(App(31,x,y,e),Or(App(27,x,y,e),App(29,x,y,e)))))
assert B==expected
macros=[];doms=[]
def domain_at(a,x):
 z,t=qall(a);assert z>0 and z not in(1,x);assert t==I(R(1,z),R(x,z));return z
def all_dom(a):z,t=qall(a);d,b=im(t);domain_at(d,z);return z,b,d
def ex_dom(a):z,t=ex(a);d,b=both(t);domain_at(d,z);return z,b
def sing_at(a,x,s):
 z,t,d=all_dom(a);assert z not in(1,x,s,4096);assert t==Iff(R(s,z),Nb(z,x));return z
def dbl_at(a,x,y,s):
 z,t,d=all_dom(a);assert z not in(1,x,y,s,4096);assert t==Iff(R(s,z),Or(Nb(z,x),Nb(z,y)));return z
def pair_at(a,x,y,p):
 s,t=ex_dom(a);z,t=ex_dom(t);assert len({1,p,s,z,4096})==5 and not({s,z}&{x,y});a,b=both(t);b,c=both(b)
 return[s,z,sing_at(a,x,s),dbl_at(b,x,y,z),dbl_at(c,s,z,p)]
def app_at(a,row,x,y,record=False):
 p,t=ex_dom(a);assert p not in(1,row,x,y,4096);r,pair=both(t);assert r==R(row,p);labs=pair_at(pair,x,y,p)
 if record:macros.append({'row':row,'arguments':[x,y],'pair_binder':p,'local_binders':labs})
def union_at(a,x,y,record=False):
 xx,t,dx=all_dom(a);yy,t,dy=all_dom(t);assert(xx,yy)==(x,y);f,r=both(t);out,alt=im(f);ant,cons=im(r);assert(ant,cons)==(alt,out)
 negleft,right=im(alt);left,z=im(negleft);assert z==F
 for field,row in((out,31),(left,27),(right,29)):app_at(field,row,x,y,record)
 if record:doms.append({'members':[x,y],'domain_probes':[domain_at(dx,x),domain_at(dy,y)]})
 return out,left,right
oldapps=union_at(A,28,4097,True);newapps=union_at(B,33,34,True)
assert all(fv(v)=={1,row,x,y}for apps,x,y in((oldapps,28,4097),(newapps,33,34))for v,row in zip(apps,(31,27,29)))
# Each alpha/probe change is paid by native rows. Alpha-equivalence is not a rule here.
def source_check(c):
 assert time.monotonic()-START<25
 assert c['source_U_pin']==UP and c['field_intake_pin']==DP and c['canonical_X0_pin']==XP and c['parent_certificate_sha256']==PP
 assert len(c['templates'])==98 and len(c['terms'])==38274<50000 and c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']
 s=c['templates'][-1];assert s['name']=='intermediateUUnionToCanonicalC1Union'and c['roots']==[s['name']]
 assert not(s['parameters']or s['guards'])and len(s['proof'])==18235 and len(s['disequalities'])==114
 assert {k:it(c,v)for k,v in c['definitions'].items()}=={'IntermediateUnion':A,'CanonicalUnion9301':B,'IntermediateWholeU':oldU,'CanonicalC1U9325':newU}
 assert it(c,s['output'])==I(A,B)
 for a,b in s['disequalities']:assert c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]
 assert not any(r['rule']in('HYP','SUBST','ALPHA','CODE_ALIAS_R00','GATE')for t in c['templates']for r in t['proof'])
 return Counter(r['rule']for r in s['proof'])
rules=source_check(C)
reader=M/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP
base=E/'review_native_implication_transport.py';assert hashlib.sha256(base.read_bytes()).hexdigest()=='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay'];proved,sizes,depths,counts=replay(C);assert len(proved)==98
negative=[]
def reject(name,edit,check=source_check):
 assert time.monotonic()-START<25;c=copy.deepcopy(C);edit(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError,StopIteration):negative.append(name)
 else:raise AssertionError(('corruption accepted',name))
reject('wrong source definition',lambda c:c['definitions'].__setitem__('IntermediateUnion',c['definitions']['CanonicalUnion9301']))
reject('wrong target definition',lambda c:c['definitions'].__setitem__('CanonicalUnion9301',c['definitions']['IntermediateUnion']))
reject('unconditional full U',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['CanonicalC1U9325']))
reject('intermediate whole U changed',lambda c:c['definitions'].__setitem__('IntermediateWholeU',c['definitions']['CanonicalC1U9325']))
reject('false source pin',lambda c:c.__setitem__('source_U_pin','0'*64))
reject('changed inherited parent',lambda c:c['templates'][0].__setitem__('output',0))
for source,apps,x,y in(('old',oldapps,28,4097),('new',newapps,33,34)):
 for v,row in zip(apps,(31,27,29)):
  try:app_at(v,row,y,x)
  except(AssertionError,KeyError,ValueError):negative.append(source+' reversed App '+str(row))
  else:raise AssertionError(('reversed App accepted',source,row))
# Guard and Boolean shape corruptions are tested on the actual retained source formulas.
for name,j,x,y in(('old wrong second binder',A,28,30),('new wrong first binder',B,34,33)):
 try:union_at(j,x,y)
 except(AssertionError,KeyError,ValueError):negative.append(name)
 else:raise AssertionError(name)
assert B!=AD(14,lambda x,d:AD(d,lambda y,e:Iff(App(31,x,y,e),And(App(27,x,y,e),App(29,x,y,e)))));negative.append('intersection in place of union differs')
for k in(0,37,75,113):reject('native missing guard '+str(k),lambda c,k=k:c['templates'][-1]['disequalities'].pop(k),replay)
reject('native HYP',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'),replay)
def badmp(c):
 j,r=next((j,r)for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP');r['args'][0]=j
reject('native forward MP',badmp,replay)
def badgen(c):
 ix={tuple(t):j for j,t in enumerate(c['terms'])};next(r for r in c['templates'][-1]['proof']if r['rule']=='GEN')['args'][0]=ix['NUM',27]
reject('native changed GEN',badgen,replay)
def badalpha(c):
 ix={tuple(t):j for j,t in enumerate(c['terms'])};next(r for r in c['templates'][-1]['proof']if r['rule']=='CALL'and'Alpha'in r['args'][0])['args'][1][0]=ix['NUM',31]
reject('native unpaid Alpha argument',badalpha,replay)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_CANONICAL_U_UNION_PASS','certificate_sha256':CP,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_reader_sha256':SP,'native_reader_sha256':RP,'source_U_pin':UP,'field_intake_pin':DP,'canonical_X0_pin':XP,'parent_sha256':PP,'literal_target':9301,'exact_field_index':8,'free_labels':[1,27,29,31],'native_templates':len(proved),'new_rows':18235,'serialized_terms':len(C['terms']),'literal_guards':114,'new_rule_counts':dict(rules),'expanded_App_checks':macros,'member_domains':doms,'negative_controls':negative,'seconds':time.monotonic()-START,'source_review_conditions':[],'required_corrections':[],'scope':'Exact intermediate Union field -> literal C1 Union9301, retaining three oriented Apps and both domains. Complete native proof replay; no whole U/C1/X0, arithmetic resource or kernel claim.'}
with(OWN/'canonical-u-union-independent-check.json').open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps(report,indent=2))