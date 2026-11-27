"""Pay the exact C1 old U outer binders in two bounded native parents."""
from pathlib import Path
import ast,copy,json,hashlib,time,sys
H=Path(__file__).resolve().parent
seed=H/'build_native_c2_gamma1_outer_alpha.py'
assert hashlib.sha256(seed.read_bytes()).hexdigest()=='b6b192d174cda3ea6e4e74155ce9ac589eaee2f1950ebe2db09f65825d615c78'
text=seed.read_text(encoding='utf-8-sig');exec(compile(text.split('source=load(')[0],str(seed),'exec'),globals())
exec(compile(ast.Module(body=[n for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)and n.name=='align_one'],type_ignores=[]),str(seed),'exec'),globals())
PHASE=sys.argv[1];assert PHASE in ('s','t')
WITNESS='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'
SOURCE='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
w=load(S/'native-c1-whole-witness-coordinate-certificate.json',WITNESS)
src=load(S/'x0-full-definition-block-v1.json',SOURCE)
# Recover both U occurrences through their actual same-witness/source conjunctions.
def fields(c):
 ts=c['terms'];false=next(i for i,z in enumerate(ts)if z==['NUM',1])
 def imp(j):assert ts[j][0]=='I';return ts[j][1:]
 def both(j):a,f=imp(j);assert f==false;a,nb=imp(a);b,f=imp(nb);assert f==false;return a,b
 def allD(j,z):t=ts[j];assert t[0]=='Q'and ts[t[1]]==['NUM',z];return imp(t[2])
 def exD(j,z):q,f=imp(j);assert f==false;t=ts[q];assert t[0]=='Q'and ts[t[1]]==['NUM',z];b,f=imp(t[2]);assert f==false;return both(b)
 return imp,both,allD,exD
wi,wb,wa,we=fields(w);si,sb,sa,se=fields(src)
# Raw U is also checked against its exact source wrapper below; same-witness field pin is explicit.
oldU=18676;A0=parse(w,oldU);assert fv(A0)=={1,27}
# C1 actual U sits under the final output witness of the literal composition clause.
j=src['roots']['X0Composition_X17']
for z in (19,20,21,22,23,24,25,26):
 _,j=sa(j,z)
 # Each pair is followed by its class/relation typing guards, not by the next pair immediately.
 if z in (20,22):
  for _ in range(4):_,j=si(j)
 elif z in (24,26):
  for _ in range(3):_,j=si(j)
_,j=si(j);_,j=se(j,27);_,j=se(j,28);_,j=sb(j);targetP,j=sb(j);targetU,_=sb(j)
assert targetP==7079 and targetU==9325
@lru_cache(None)
def count_binders(a,x):
 if a[0]in('F','R'):return 0
 if a[0]=='I':return count_binders(a[1],x)+count_binders(a[2],x)
 return (a[1]==x)+count_binders(a[2],x)
def replace_one(a,x,y):
 if a[0]in('F','R'):return a
 if a[0]=='I':return('I',replace_one(a[1],x,y),replace_one(a[2],x,y))
 z,b=a[1:]
 if z==x:
  assert y not in fv(b)-{x};return('Q',y,subst(b,x,y))
 return('Q',z,replace_one(b,x,y))
A=A0
if PHASE=='t':
 for x,y in ((40,29),(41,30)):
  assert count_binders(A,x)==1;A=replace_one(A,x,y)
 sp=H/'native-c1-old-u-s-outer-alpha-certificate.json';sc=json.loads(sp.read_text())
 assert sc['old_witness_sha256']==WITNESS and parse(sc,sc['definitions']['Output'])==A
cur=A;chain=None;stages=[];start=time.monotonic();steps.clear()
for x,y in (((40,29),(41,30))if PHASE=='s'else((42,31),(43,32))):
 assert count_binders(cur,x)==1
 nxt=replace_one(cur,x,y);assert fv(cur)==fv(nxt)=={1,27}
 p=align_one(cur,nxt);assert nodes[p][2]==I(enc(cur),enc(nxt))
 chain=p if chain is None else compose(chain,p)
 stages.append({'old_binder':x,'new_binder':y,'input':enc(cur),'output':enc(nxt),'terms':len(terms),'nodes':len(nodes),'guards':len(required(p))});cur=nxt
name='c1OldUToSAlignedOldU'if PHASE=='s'else'c1SAlignedOldUToFourAlignedOldU'
added=[export(name,(),chain,[list(p)for p in sorted(required(chain))])]
cert={**base,'format':'native-c1-old-u-'+PHASE+'-outer-alpha-v1','templates':prefix['templates']+added,'roots':[name],
 'definitions':{'Input':enc(A),'Output':enc(cur),'OriginalOldU18676':enc(A0),'CanonicalU9325':enc(parse(src,targetU))},
 'old_witness_sha256':WITNESS,'canonical_source_sha256':SOURCE,'parent_certificate_sha256':PIN,'stages':stages,
 'meaning':'Actual closed native C1 outer U alpha. Exact old P and old Well/Union layouts remain. No canonical U, whole-P transport, arbitrary substitution rule, or kernel claim.'}
p=M/'check-native-library-q218.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
for st in ast.parse(p.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(p)};exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay']
done,sizes,depths,counts=replay(cert);assert not counts.get('CODE_ALIAS_R00',0)
negative=[]
for mode in ('delete_guard','open_hypothesis','future_mp','wrong_output','reverse_endpoint','wrong_gen_binder'):
 bad=copy.deepcopy(cert);root=bad['templates'][-1]
 if mode=='delete_guard':del root['disequalities'][0]
 elif mode=='open_hypothesis':root['proof'][0]['rule']='HYP'
 elif mode=='future_mp':
  j=next(j for j,r in enumerate(root['proof'])if r['rule']=='MP');root['proof'][j]['args'][0]=j
 elif mode=='wrong_output':root['output']=enc(cur)
 elif mode=='reverse_endpoint':root['output']=I(enc(cur),enc(A))
 else:
  j=next(j for j,r in enumerate(root['proof'])if r['rule']=='GEN');root['proof'][j]['args'][0]=num(9999)
 try:replay(bad)
 except(AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(('accepted corruption',mode))
assert len(terms)<=50000 and len(nodes)<=50000
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<=3*1048576;assert time.monotonic()-start<25
stem='native-c1-old-u-'+PHASE+'-outer-alpha'
with(H/(stem+'-certificate.json')).open('xb')as f:f.write(raw)
report={'status':'NATIVE_REPLAY_AND_SOURCE_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'root_rows':len(added[0]['proof']),'guards':len(added[0]['disequalities']),'templates':len(done),'terms':len(terms),'nodes':len(nodes),'tree_nodes':sizes[name],'tree_depth':depths[name],'negative_controls':negative,'seconds':time.monotonic()-start,'stages':stages,'align_steps':dict(steps),'old_witness_sha256':WITNESS,'canonical_source_sha256':SOURCE,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
with(H/(stem+'-generation.json')).open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
