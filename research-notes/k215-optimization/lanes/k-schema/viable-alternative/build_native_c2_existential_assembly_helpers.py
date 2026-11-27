"""Concrete C2 known-field adapter plus small closed existential helpers."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,json,hashlib,copy,time
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
def load(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
base=load(H/'native-neighborhood-probe-change-certificate.json',PP);prefix=copy.deepcopy(base);terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=M/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
exec(compile(ast.Module(body=[n for n in ast.parse(builder.read_text()).body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
# Versioned local resource cap; no accepted builder file is changed.
def T(k,*a):
 key=(k,*a)
 if key not in ix:
  assert time.monotonic()-START<25 and len(terms)<50000;ix[key]=len(terms);terms.append(list(key))
 return ix[key]
F=T('NUM',1);ZERO=T('NUM',0)
def join(a,b):
 aa=nodes[a][2];bb=nodes[b][2];h=hyp(I(aa,N(bb)));return abstract(h,mp(mp(h,a),b))
def left(a):return neg_imp_left(a)
def right(a):return dne(neg_imp_right(a))
def abs_many(hs,p):
 for h in reversed(hs):p=abstract(h,p)
 return p
added=[]
def save(name,params,p):
 s=export(name,params,p);added.append(s);return s
h,x,a,b=[T('VAR','c2Exists',v) for v in ('h','x','a','b')]
raw=hyp(I(h,I(a,b)));hh=hyp(h);neg=contra(mp(raw,hh));ctr=abstract(raw,abstract(hh,neg))
qctr=lift(x,ctr)
vh=hyp(I(h,Q(x,h)));qh=hyp(Q(x,I(h,I(a,b))));qhneg=mp(qctr,qh)
u=mp(mp(call('conditionalForallLift',h,x,N(b),N(a)),vh),qhneg)
hh=hyp(h);out=contra(mp(u,hh));p=abs_many([vh,qh,hh],out)
assert nodes[p][2]==I(I(h,Q(x,h)),I(Q(x,I(h,I(a,b))),I(h,I(EX(x,a),EX(x,b)))))
save('nativeC2ConditionalExists',(h,x,a,b),p)
# Conjunction vacuity from two closed vacuity theorems.
h,d,x=[T('VAR','c2PairVac',v) for v in ('h','d','x')]
hh=hyp(h);dd=hyp(d);intro=abs_many([hh,dd],join(hh,dd));qintro=gen(x,intro)
hv=hyp(I(h,Q(x,h)));dv=hyp(I(d,Q(x,d)));pair=hyp(AND(h,d));qh=mp(hv,left(pair));qd=mp(dv,right(pair))
qdi=forall_mp(x,qh,qintro);out=forall_mp(x,qd,qdi)
p=abs_many([hv,dv,pair],out);assert nodes[p][2]==I(I(h,Q(x,h)),I(I(d,Q(x,d)),I(AND(h,d),Q(x,AND(h,d)))))
save('nativeC2PairVacuity',(h,d,x),p)
# Exact propositional helpers, all with at most five formula parameters.
h,d,t=[T('VAR','c2Uncurry',v) for v in ('h','d','t')]
q=hyp(I(h,I(d,t)));pair=hyp(AND(h,d));p=abs_many([q,pair],mp(mp(q,left(pair)),right(pair)))
save('nativeC2Uncurry',(h,d,t),p)
h,do,dn,ea,eb=[T('VAR','c2Outer',v) for v in ('h','do','dn','ea','eb')]
dmap=hyp(I(do,dn));inner=hyp(I(AND(h,do),I(ea,eb)));hh=hyp(h);old=hyp(AND(do,ea));op=left(old);e=right(old)
new=join(mp(dmap,op),mp(mp(inner,join(hh,op)),e));p=abs_many([dmap,inner,hh,old],new)
save('nativeC2OuterRowMap',(h,do,dn,ea,eb),p)
h,a,b=[T('VAR','c2GuardedMP',v) for v in ('h','a','b')]
u=hyp(I(h,I(a,b)));v=hyp(I(h,a));hh=hyp(h);p=abs_many([u,v,hh],mp(mp(u,hh),mp(v,hh)))
save('nativeC2GuardedMP',(h,a,b),p)
# Import only reachable formula DAGs, not any parent proof as an axiom.
def im(c,j):
 memo={}
 def go(i):
  if i in memo:return memo[i]
  z=c['terms'][i];k=z[0]
  assert k in ('NUM','I','R','Q')
  v=T(*z) if k=='NUM' else T(k,go(z[1]),go(z[2]));memo[i]=v;return v
 return go(j)
w=load(H/'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad')
s=load(H/'native-actual-c2-witness-support-certificate.json','f33735e890391d347f4ab9faae0543f6b4ec95c1016e3a70e210a0e64a530c2d')
c=load(H/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')
def parts(i):
 neg,f=terms[i][1:];assert f==F;a,nb=terms[neg][1:];b,f=terms[nb][1:];assert f==F;return a,b
Hf=im(c,c['roots']['EmptyClass_X17']);Do=im(s,s['definitions']['OldDomain22']);Co=im(s,s['definitions']['OldDomain23']);Wo=im(s,s['definitions']['OldWell22_23']);Dn=im(s,s['definitions']['ActualC2Domain22']);Cn=im(s,s['definitions']['ActualC2Domain23']);Wn=im(s,s['definitions']['ActualC2Well22_23'])
Body=im(w,w['definitions']['Constant_support_body']);oldbundle,fg=parts(Body);Foo,Eoo=parts(fg);co,rest=parts(oldbundle);wo,rest=parts(rest);Pold,rest=parts(rest);Uold,rest=parts(rest);Cl,rest=parts(rest);EC,NA=parts(rest)
assert (co,wo)==(Co,Wo)
Fn=im(c,13385);En=im(c,13437)
Bn=AND(Cn,AND(Wn,AND(Pold,AND(Uold,AND(Fn,En)))))
Support=I(AND(Do,AND(Co,Wo)),AND(Dn,AND(Cn,Wn)));FM=I(Foo,Fn);EM=I(Hf,En)
hs=hyp(Support);hf=hyp(FM);he=hyp(EM);hh=hyp(Hf);hd=hyp(Do);hb=hyp(Body)
ob=left(hb);fgp=right(hb);co=left(ob);ob=right(ob);wo=left(ob);ob=right(ob);po=left(ob);ob=right(ob);uo=left(ob)
converted=mp(hs,join(hd,join(co,wo)));cw=right(converted);cn=left(cw);wn=right(cw);fn=mp(hf,left(fgp));en=mp(he,hh)
res=join(cn,join(wn,join(po,join(uo,join(fn,en)))));p=abs_many([hs,hf,he,hh,hd,hb],res)
assert nodes[p][2]==I(Support,I(FM,I(EM,I(Hf,I(Do,I(Body,Bn))))))
save('nativeC2KnownFieldsPointwise',(),p)
cert={**base,'format':'native-c2-existential-assembly-helpers-v1','templates':prefix['templates']+added,'roots':[s['name']for s in added],'parent_certificate_sha256':PP,'definitions':{'CanonicalEmptyClass17':Hf,'OldDomain22':Do,'ActualDomain22':Dn,'OldSupportBody23':Body,'PartialCanonicalSupportBody23':Bn,'OldP22':Pold,'OldU22':Uold,'ActualFun':Fn,'ActualEdges':En,'SupportMap':Support,'FunMap':FM,'EdgeMap':EM},'meaning':'Five generic closed logical helpers and one concrete conditional known-field adapter. The latter explicitly awaits actual support/Fun/edge proof applications. No P/U conversion or C2 endpoint is assumed.'}
reader=H/'review_native_empty_relation_steps.py';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);done,sz,dp,ct=env['ns']['replay'](cert)
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and time.monotonic()-START<25
out=H/'native-c2-existential-assembly-helpers-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'HELPERS_NATIVE_REPLAY_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'nodes':len(nodes),'templates':len(done),'roots':{s['name']:{'rows':len(s['proof']),'params':len(s['parameters'])}for s in added},'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
out=H/'native-c2-existential-assembly-helpers-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
