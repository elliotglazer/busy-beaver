"""Concrete C1 same-witness output map retaining explicit old P/U."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import json,hashlib,copy,time
H=Path(__file__).resolve().parent;START=time.monotonic()
SAVED={'premise':('native-c1-canonical-premise-supplied-witness-linked-certificate.json','e1801ba8836bf9c4e1f3d7f0795af203ce8faed4c8deb40710e95db0cdda42f5','build_native_c1_canonical_premise_supplied_witness.py','d69266348fee575c3d6918b98bd21c309e6c8370b936e7c03717197834f80d49','check(link);neg=[]'),'fun':('native-c1-output-fun-forward-linked-certificate.json','c709371ee04b8335ec8a355d98c09705a8547c9076a0daae100d7377713de783','build_native_c1_output_fun_forward_linked.py','3aa4663bbe4af3a7b8b1b5733dc8ac2df2fc6df999b686e342a3c2a050fe7b22','check(link);negative=[]'),'compose':('native-c1-complete-compose-linked-certificate.json','7a6fdcbb65b28f71b0a7fef1c72fafb37e5701f6bb9a6a725504ef31b674d784','build_native_c1_complete_compose_linked.py','03f6dc222378ca3016aaa4f12f2df28472f9858b9db6925e5d24cfcdcb0576b3','check(link);negative=[]')}
NATIVE={'support':('native-actual-c1-witness-support-certificate.json','0cfbb305967f5578506fd872d31124755eb0a9556d308685936254bd78a2eca5'),'helpers':('native-c1-partial-witness-helpers-certificate.json','5c5c908517c9e7beafef2136cc659a780dafe8d11eb646ed0fe0ef432b3f147d')}
def load(n,p):
 raw=(H/n).read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==p;return json.loads(raw)
parents={};counts={}
# These are three explicitly pinned finite proof linkages, not arbitrary imports.
for alias,(file,pin,producer,pp,stop)in SAVED.items():
 p=H/producer;assert hashlib.sha256(p.read_bytes()).hexdigest()==pp;txt=p.read_text();assert txt.count(stop)==1;d={'__file__':str(p)};exec(compile(txt.split(stop)[0]+'check(link)\n',str(p),'exec'),d);c=load(file,pin)
 # Saved negative tests appended unused interned terms. Retain their exact suffix.
 ts=d['link']['terms'];assert c['terms'][:len(ts)]==ts
 for j,z in enumerate(c['terms'][len(ts):],len(ts)):
  assert (z[0]=='NUM'and len(z)==2 and type(z[1])is int and z[1]>=0)or(z[0]in('I','Q','R','E')and len(z)==3 and all(type(v)is int and 0<=v<j for v in z[1:]))
 ts.extend(c['terms'][len(ts):]);d['pool']={tuple(z):j for j,z in enumerate(ts)};assert len(d['pool'])==len(ts)
 assert c==d['link'];d['check'](c);parents[alias]=c;counts[alias]={'link_rows':len(c['proof']),'producer_replayed_all_native_parents':True}
for alias,(file,pin)in NATIVE.items():parents[alias]=load(file,pin)
p=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';env={'__file__':str(p)};exec(compile(p.read_text().split('SUBPIN=')[0],str(p),'exec'),env);replay=env['ns']['replay'];done={}
for a in NATIVE:done[a]=replay(parents[a])[0];counts[a]={'native_templates':len(done[a])}
O=load('native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86');S=load('x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')
T=[];pool={}
def mk(k,*a):
 key=(k,*a)
 if key not in pool:assert len(T)<50000 and time.monotonic()-START<25;pool[key]=len(T);T.append(list(key))
 return pool[key]
def im(c,j,binding=None):
 binding=binding or {};memo={}
 def go(i):
  if i in binding:return binding[i]
  if i in memo:return memo[i]
  z=c['terms'][i]
  if z[0]=='NUM':v=mk(*z)
  else:assert z[0]in('I','Q','R','E');v=mk(z[0],go(z[1]),go(z[2]))
  memo[i]=v;return v
 return go(j)
F=mk('NUM',1);I=lambda a,b:mk('I',a,b);N=lambda a:I(a,F);A=lambda a,b:N(I(a,N(b)));Q=lambda x,a:mk('Q',mk('NUM',x),a);EX=lambda x,a:N(Q(x,N(a)))
Allowed={'support':['actualC1WitnessSupportToCanonicalSupport'],'helpers':['c1KnownOutputFieldsPointwise','nativeC2ConditionalExists','c1OldRowDomain27VacuousAt28','c1OldRowDomain27ToCanonical','c1OuterRowMap','c1ExistsMap','composition']}
def output(alias,name,args):
 if alias in SAVED:assert name=='closed_'+alias and not args;return im(parents[alias],parents[alias]['output'])
 assert name in Allowed[alias];s=done[alias][name];assert len(args)==len(s['parameters'])and not s['guards'];bind=dict(zip(s['parameters'],args))
 for a,b in s['disequalities']:
  x,y=T[im(parents[alias],a,bind)],T[im(parents[alias],b,bind)];assert x[0]==y[0]=='NUM'and type(x[1])is int and type(y[1])is int and x[1]!=y[1]
 return im(parents[alias],s['output'],bind)
Do,Dn=im(O,6544),im(S,589);Bo=im(O,O['definitions']['Composition_support_body']);Po,Uo=im(O,7415),im(O,18676);Fn,Cn=im(S,9385),im(S,9402);Bn=A(im(S,594),A(im(S,2210),A(Po,A(Uo,A(Fn,Cn)))))
Eo,En=EX(28,Bo),EX(28,Bn);Ro,Rn=A(Do,Eo),A(Dn,En);Old,New=EX(27,Ro),EX(27,Rn)
assert Ro==im(O,O['definitions']['Composition_row_body']);premiseProof=output('premise','closed_premise',[]);assert T[premiseProof][0]=='I'and T[premiseProof][2]==Old;Hc=T[premiseProof][1];assert Hc==A(im(S,284),im(S,8258))
assert output('fun','closed_fun',[])==I(im(O,34205),Fn)and output('compose','closed_compose',[])==I(im(O,32530),Cn)
assert im(parents['helpers'],parents['helpers']['definitions']['OldSupportBody28'])==Bo and im(parents['helpers'],parents['helpers']['definitions']['PartiallyCanonicalSupportBody28'])==Bn
rows=[]
def call(alias,name,args=()):
 f=output(alias,name,list(args));rows.append({'rule':'CALL','parent':alias,'export':name,'args':list(args),'formula':f});return len(rows)-1
def mp(a,b):
 z=T[rows[a]['formula']];assert z[0]=='I'and z[1]==rows[b]['formula'];rows.append({'rule':'MP','args':[a,b],'formula':z[2]});return len(rows)-1
def apply(p,*xs):
 for x in xs:p=mp(p,x)
 return p
def gen(x,p):
 rows.append({'rule':'GEN','args':[mk('NUM',x),p],'formula':Q(x,rows[p]['formula'])});return len(rows)-1
p=apply(call('helpers','c1KnownOutputFieldsPointwise'),call('support','actualC1WitnessSupportToCanonicalSupport'),call('fun','closed_fun'),call('compose','closed_compose'));assert rows[p]['formula']==I(Do,I(Bo,Bn));qp=gen(28,p)
p=apply(call('helpers','nativeC2ConditionalExists',(Do,mk('NUM',28),Bo,Bn)),call('helpers','c1OldRowDomain27VacuousAt28'),qp);assert rows[p]['formula']==I(Do,I(Eo,En))
p=apply(call('helpers','c1OuterRowMap',(Do,Dn,Eo,En)),call('helpers','c1OldRowDomain27ToCanonical'),p);assert rows[p]['formula']==I(Ro,Rn)
p=mp(call('helpers','c1ExistsMap',(mk('NUM',27),Ro,Rn)),gen(27,p));assert rows[p]['formula']==I(Old,New)
p=apply(call('helpers','composition',(Hc,Old,New)),call('premise','closed_premise'),p);assert rows[p]['formula']==I(Hc,New)
@lru_cache(None)
def fv(i):
 z=T[i]
 if z[0]=='NUM':assert z[1]==1;return frozenset()
 if z[0]=='R':return frozenset(T[k][1]for k in z[1:])
 if z[0]=='I':return fv(z[1])|fv(z[2])
 assert z[0]=='Q';return fv(z[2])-{T[z[1]][1]}
assert fv(Do)=={1,27}and fv(Po)==fv(Uo)=={1,27}and fv(New)=={1,17,21,23,25}
pins={a:v[1]for a,v in SAVED.items()}|{a:v[1]for a,v in NATIVE.items()}
link={'format':'native-c1-partial-canonical-same-witness-linked-v1','parent_pins':pins,'terms':T,'proof':rows,'endpoint':p,'output':I(Hc,New),'definitions':{'CanonicalPremise':Hc,'OriginalSameWitness':Old,'PartiallyCanonicalSameWitness':New,'OldDomain27':Do,'CanonicalDomain27':Dn,'OldSupportBody28':Bo,'PartialSupportBody28':Bn,'RetainedOldP27':Po,'RetainedOldU27':Uo,'NeededCanonicalP7079':im(S,7079),'NeededCanonicalU9325':im(S,9325)},'meaning':'Canonical EC17 AND canonical input Fun23X17Y19 imply a supplied Ex27/Ex28 witness with canonical D/Well/outputFun/Compose and the exact retained OLD P/U fields. Not full C1.'}
def check(c):
 assert c['parent_pins']==pins and c['terms']==T and c['definitions']==link['definitions'];acc=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':f=output(r['parent'],r['export'],r['args'])
  elif r['rule']=='MP':
   a,b=r['args'];assert 0<=a<j and 0<=b<j;z=T[acc[a]];assert z[0]=='I'and z[1]==acc[b];f=z[2]
  else:
   assert r['rule']=='GEN';x,a=r['args'];assert T[x][0]=='NUM'and type(T[x][1])is int and T[x][1]>=0 and 0<=a<j;f=mk('Q',x,acc[a])
  assert f==r['formula'];acc.append(f)
 assert c['endpoint']==len(rows)-1 and len(acc)==len(rows)and c['output']==acc[-1]==I(Hc,New)
check(link);negative=[]
def bad(name,edit):
 c=copy.deepcopy(link);edit(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
 else:raise AssertionError(name)
bad('assume canonical P',lambda c:c['definitions'].__setitem__('RetainedOldP27',c['definitions']['NeededCanonicalP7079']))
bad('assume canonical U',lambda c:c['definitions'].__setitem__('RetainedOldU27',c['definitions']['NeededCanonicalU9325']))
bad('drop premise',lambda c:c.__setitem__('output',New))
for idx,r in enumerate(rows):
 if r['rule']=='GEN':bad('wrong binder GEN '+str(idx),lambda c,idx=idx:c['proof'][idx]['args'].__setitem__(0,mk('NUM',29)))
for idx in [i for i,r in enumerate(rows)if r['rule']=='MP'][::2]:bad('self MP '+str(idx),lambda c,idx=idx:c['proof'][idx]['args'].__setitem__(0,idx))
for alias in pins:
 bad('wrong parent pin '+alias,lambda c,alias=alias:c['parent_pins'].__setitem__(alias,'0'*64))
 idx=next(i for i,r in enumerate(rows)if r['rule']=='CALL'and r['parent']==alias);bad('replace proof with HYP '+alias,lambda c,idx=idx:c['proof'][idx].__setitem__('rule','HYP'))
for ix in range(103,108):
 c=copy.deepcopy(parents['helpers']);c['templates'][ix]['output']=c['templates'][ix-1]['output']
 try:replay(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append('native helper endpoint '+str(ix))
 else:raise AssertionError(ix)
assert time.monotonic()-START<25
raw=(json.dumps(link,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20
p=H/'native-c1-partial-canonical-same-witness-linked-certificate.json';assert not p.exists();p.write_bytes(raw)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'C1_PARTIAL_CANONICAL_SAME_WITNESS_NATIVE_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(T),'rows':len(rows),'parent_pins':pins,'replayed_parent_counts':counts,'GEN_rows':[j for j,r in enumerate(rows)if r['rule']=='GEN'],'negative_controls':negative,'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'remaining_exact_maps':['old witness P7415 -> canonical P7079','old witness U18676 -> canonical U9325'],'full_C1_proved':False}
p=H/'native-c1-partial-canonical-same-witness-linked-generation.json';assert not p.exists();p.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
