"""Independent exact C1 Compose and output-Fun source/native/link audit.
Only pinned independent reader definitions are reused; no producer executes.
"""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
OWN=Path(__file__).resolve().parent;CHECKER=Path(__file__).resolve()
ref=OWN.parent/'logical-basis/bb195-metatheory/check-c1-compose-output-app-independent.py'
REFPIN='1f4a056f37a04ae485b5f02a4a3bcd77459b0b986d4fd060d6b20fdd9363a08d'
assert hashlib.sha256(ref.read_bytes()).hexdigest()==REFPIN
# The prefix reconstructs the actual enclosing C1 witness on both sides.
env={'__file__':str(ref)};exec(compile(ref.read_text().split('v=H/')[0],str(ref),'exec'),env)
globals().update({k:v for k,v in env.items()if k not in('__file__','__builtins__')})
subreader=H/'check-native-actual-c2-witness-support-independent.py'
assert hashlib.sha256(subreader.read_bytes()).hexdigest()=='6ef998fe5a1434b439d65aad2fd700f6275b8634fcb0335caf3cdc30ff9fa586'
exec(compile(ast.Module(body=[n for n in ast.parse(subreader.read_text()).body if isinstance(n,ast.FunctionDef)and n.name=='substitute_free'],type_ignores=[]),str(subreader),'exec'))
LP='7a6fdcbb65b28f71b0a7fef1c72fafb37e5701f6bb9a6a725504ef31b674d784'
L=load(K/'native-c1-complete-compose-linked-certificate.json',LP)
NOTE='af15eb33a37034c48c5d33158db6e49ebe137c88c70cd3846e5c8302f52c366a'
assert hashlib.sha256((K/'native-c1-complete-compose-linked-proof.txt').read_bytes()).hexdigest()==NOTE
specs={
 'outer':(K/'native-c1-compose-both-outer-certificate.json','fb31dbd3bbbded5a04f1a5381d02f2bcebd99a002b87b9be19d22cf6fb92db56'),
 'app':(K/'native-c1-compose-output-app-certificate.json','283f6fc73a1fd3a83e057e2c1df18cadda26b619f7e534e41e4b35171af9090f'),
 'forward':(K/'native-c1-compose-intermediate-forward-certificate.json','471ace682cd8fcbda202a3bbc27a349075b58f8abf38bf968c14aafb6ed8526f'),
 'reverse':(K/'native-c1-compose-intermediate-reverse-certificate.json','cf26f6a93c6d14c65b549a2038a40a0b72ad7f5fd3e04836ab186104dbbf0810'),
 'helpers':(K/'native-c1-compose-assembly-helpers-certificate.json','32d63778760feea445e61062af1bd238407fb347dc4848e0d79181b67840b307')}
certs={k:load(*v)for k,v in specs.items()};maps={k:canon(c['terms'])for k,c in certs.items()}
FP='6771addbf61f88cc0ed7e105b5146a4611eccc0686016acd5bcaba46f33bcef6';first=load(K/'native-c1-compose-outer6to29-certificate.json',FP)
assert first['templates'][:97]==P['templates']and first['terms'][:len(P['terms'])]==P['terms']and first['parent_certificate_sha256']==PP
assert certs['outer']['templates'][:98]==first['templates']and certs['outer']['terms'][:len(first['terms'])]==first['terms']and certs['outer']['parent_certificate_sha256']==FP
for alias,c in certs.items():
 assert c['source_pin']==P['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 assert not any(r['rule']in('HYP','SUBST','CODE_ALIAS_R00')for s in c['templates']for r in s['proof'])
 if alias!='outer':assert c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']and c['parent_certificate_sha256']==PP
 if alias!='helpers':assert c['source_witness_sha256']==OP and c['full_x0_sha256']==SP
 for s in c['templates'][97:]:
  assert not s['guards']
  for x,y in s['disequalities']:assert c['terms'][x][0]==c['terms'][y][0]=='NUM'and c['terms'][x][1]!=c['terms'][y][1]
# Actual outer binder changes. Substitution only reconstructs intended statements;
# the proof is supplied by the separately replayed native Alpha derivations.
assert ct[ocompose][:2]==('Q',num(6))and not({29,30}&bound(ocompose))
first_outer=q(29,substitute_free(ct[ocompose][2],6,29))
d29,inner=allguard(first_outer,29);assert ct[inner][:2]==('Q',num(7))
second_outer=q(29,i(d29,q(30,substitute_free(ct[inner][2],7,30))))
assert fv(ocompose)==fv(second_outer)==fv(ncompose)=={1,23,25,27}
assert db(ocompose)==db(first_outer)==db(second_outer)==db(ncompose)
assert {k:maps['outer'][v]for k,v in certs['outer']['definitions'].items()}=={'OriginalCompose32530':ocompose,'FirstOuter29Compose':first_outer,'BothOuter29_30Compose':second_outer}
for s,left,right,rows,ng in zip(certs['outer']['templates'][97:],[ocompose,first_outer,ocompose],[first_outer,second_outer,second_outer],[2453,2417,2421],[25,25,49]):
 assert not s['parameters']and maps['outer'][s['output']]==i(left,right)and len(s['proof'])==rows and len(s['disequalities'])==ng
oldD=lambda x:q(2,i(R(1,2),R(x,2)))
newD=lambda x:q(x+1,i(R(1,x+1),R(x,x+1)))
def layers(j):
 ds=[]
 for x in(29,30):d,j=allguard(j,x);ds.append(d)
 return ds,j
ods,mo=layers(second_outer);nds,mn=layers(ncompose)
assert ods==[oldD(29),oldD(30)]and nds==[newD(29),newD(30)]
po,eo=imp(conj(mo)[0]);pn,en=imp(conj(mn)[0])
assert imp(conj(mo)[1])==(eo,po)and imp(conj(mn)[1])==(en,pn)
assert po==substitute_free(substitute_free(a['AppH'],6,29),7,30)and pn==b['AppH']
_,oldmatrix=allguard(allguard(ocompose,6)[1],7);oldex=imp(conj(oldmatrix)[0])[1]
assert eo==substitute_free(substitute_free(oldex,6,29),7,30)and en==sm[9393]
odz,opa=conj(exists(eo,33));ndz,npa=conj(exists(en,31));oaf,oag=conj(opa);naf,nag=conj(npa)
assert odz==oldD(33)and ndz==newD(31)
assert naf==sm[2933]and nag==sm[2770]
assert oaf==substitute_free(substitute_free(om[30891],6,29),7,30)
assert oag==substitute_free(substitute_free(om[32512],6,29),7,30)
assert fv(oaf)=={1,23,29,33}and fv(oag)=={1,25,30,33}and fv(naf)=={1,23,29,31}and fv(nag)=={1,25,30,31}
for alias,expected in [('app',[i(po,pn),i(pn,po)]),('forward',[i(eo,en)]),('reverse',[i(en,eo)])]:
 assert [maps[alias][s['output']]for s in certs[alias]['templates'][97:]]==expected
 assert all(not s['parameters']for s in certs[alias]['templates'][97:])
# Independently specify the two generic helpers, not just their instantiated use.
def chain(*xs):
 z=xs[-1]
 for x in reversed(xs[:-1]):z=i(x,z)
 return z
Iff=lambda x,y:And(i(x,y),i(y,x))
helpers=certs['helpers'];hm=maps['helpers']
s=helpers['templates'][97];aa,bb,cc,dd=[hm[x]for x in s['parameters']]
assert hm[s['output']]==chain(i(aa,bb),i(bb,aa),i(cc,dd),i(dd,cc),Iff(aa,cc),Iff(bb,dd))and not s['disequalities']
s=helpers['templates'][98];aa,bb,cc,dd=[hm[x]for x in s['parameters']]
assert hm[s['output']]==chain(i(cc,aa),i(bb,dd),i(aa,bb),i(cc,dd))and not s['disequalities']
for s,x in zip(helpers['templates'][99:],[29,30]):assert not s['parameters']and hm[s['output']]==i(newD(x),oldD(x))and len(s['disequalities'])==5
assert {k:hm[v]for k,v in helpers['definitions'].items()}=={'OldDomain29':oldD(29),'CanonicalDomain29':newD(29),'OldDomain30':oldD(30),'CanonicalDomain30':newD(30)}
# Strict existing independent primitive checker, with exact Q218 GATE semantics.
rp=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
br=W/'lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py';assert hashlib.sha256(br.read_bytes()).hexdigest()=='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
e={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),e);replay=e['ns']['replay'];verified={};rulecounts={}
for alias,c in certs.items():assert time.monotonic()-START<25;verified[alias],_,_,count=replay(c);rulecounts[alias]=dict(count)
allowed={k:set(c['roots'])for k,c in certs.items()};allowed['helpers']|={'composition','distribution'}
for name in('composition','distribution'):
 s=verified['helpers'][name];pars=[hm[x]for x in s['parameters']];assert not s['guards']and not s['disequalities']
 if name=='composition':aa,bb,cc=pars;want=chain(i(aa,bb),i(bb,cc),i(aa,cc))
 else:aa,bb,zz=pars;want=i(mk('Q',zz,i(aa,bb)),i(mk('Q',zz,aa),mk('Q',zz,bb)))
 assert hm[s['output']]==want

def native(alias,name,args):
 assert name in allowed[alias];c=certs[alias];s=verified[alias][name];assert len(args)==len(s['parameters'])and not s['guards'];binding=dict(zip(s['parameters'],args))
 @lru_cache(None)
 def val(j):
  if j in binding:return binding[j]
  t=c['terms'][j]
  if t[0]=='NUM':return mk(*t)
  assert t[0]in('I','Q','R','E');return mk(t[0],val(t[1]),val(t[2]))
 for x,y in s['disequalities']:
  u,v=ct[val(x)],ct[val(y)];assert u[0]==v[0]=='NUM'and u[1]!=v[1]
 return val(s['output'])

def linkcheck(packet,pins,defs,target,count):
 assert packet['parent_pins']==pins and len(packet['proof'])==count
 ts=packet['terms'];assert len(set(map(tuple,ts)))==len(ts)
 for j,t in enumerate(ts):
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0
  else:assert t[0]in('I','Q','R','E')and len(t)==3 and all(type(x)is int and 0<=x<j for x in t[1:])
 pm=canon(ts);assert {k:pm[v]for k,v in packet['definitions'].items()}==defs;out=[]
 for j,r in enumerate(packet['proof']):
  args=r['args']
  if r['rule']=='CALL':f=native(r['parent'],r['export'],[pm[z]for z in args])
  elif r['rule']=='MP':
   assert len(args)==2 and all(type(z)is int and 0<=z<j for z in args);aa,bb=imp(out[args[0]]);assert aa==out[args[1]];f=bb
  else:
   assert r['rule']=='GEN'and len(args)==2;z,k=args;assert type(k)is int and 0<=k<j and ct[pm[z]][0]=='NUM';f=mk('Q',pm[z],out[k])
  assert f==pm[r['formula']];out.append(f)
 assert packet['endpoint']==len(out)-1 and out[-1]==pm[packet['output']]==target
 return out
pins={k:v[1]for k,v in specs.items()};defs={'OriginalCompose32530':ocompose,'PaidOuter29_30Compose':second_outer,'CanonicalCompose9402':ncompose,'OldMatrix':mo,'CanonicalMatrix':mn}
check=lambda c:linkcheck(c,pins,defs,i(ocompose,ncompose),27)
rows=check(L);gens=[(j,L['terms'][r['args'][0]][1])for j,r in enumerate(L['proof'])if r['rule']=='GEN'];assert gens==[(13,30),(20,29)]
assert rows[8]==i(mo,mn)and rows[22]==i(second_outer,ncompose)
# Optional sibling Fun link, with its own exact endpoints and actual parents.
FLP='c709371ee04b8335ec8a355d98c09705a8547c9076a0daae100d7377713de783';FL=load(K/'native-c1-output-fun-forward-linked-certificate.json',FLP)
FN='c425d688b0ea158403c24e2b695289844f992190629bcfb5b5389689ed645eab';assert hashlib.sha256((K/'native-c1-output-fun-forward-linked-proof.txt').read_bytes()).hexdigest()==FN
fspecs={'range':(H/'native-c1-output-range-forward-certificate.json','7251d5460b2b64cf68043fe043c614507c8b415851563fc4180ac8630f4e609d'),'total':(H/'native-c1-output-total-forward-certificate.json','b62ed3db1c9b19df25cb90c2049d9bc1ffab2373a6d81d8a72f624cd80b26bef'),'adapter':(W/'lanes/equality-seed/full-q-n-calculus/native-c2-conjunction-adapter-certificate.json','dffbc09ccc49a8c36cb8d68c8d14f995539387f6cf3bc67245da2e05d851993f')}
for alias,sp in fspecs.items():
 c=load(*sp);certs[alias]=c;maps[alias]=canon(c['terms']);assert c['source_pin']==P['source_pin'];verified[alias],_,_,count=replay(c);rulecounts[alias]=dict(count);allowed[alias]=set(c['roots'])
oldrange,oldtotal=conj(ofun);newrange,newtotal=conj(nfun)
assert(oldrange,oldtotal,newrange,newtotal)==(om[34179],om[34202],sm[9350],sm[9382])
assert fv(ofun)==fv(nfun)=={1,17,21,27}and fv(oldtotal)==fv(newtotal)=={1,17,27}
assert FL['full_x0_sha256']==SP and FL['actual_witness_sha256']==OP
fdefs={'CanonicalC1OutputFun27X17Z21':nfun,'OldC1OutputFun27X17Z21':ofun,'CanonicalRange':newrange,'OldRange':oldrange,'CanonicalTotal':newtotal,'OldTotal':oldtotal}
fpins={k:v[1]for k,v in fspecs.items()};fcheck=lambda c:linkcheck(c,fpins,fdefs,i(ofun,nfun),5)
frows=fcheck(FL);assert frows[1]==i(oldrange,newrange)and frows[3]==i(oldtotal,newtotal)
negative=[]
def reject(c,label,fn):
 assert time.monotonic()-START<25
 try:fn(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for index in(97,98,99):
 for mode in('guard','GEN','selfMP'):
  c=copy.deepcopy(certs['outer']);s=c['templates'][index]
  if mode=='guard':del s['disequalities'][len(s['disequalities'])//2]
  elif mode=='GEN':next(r for r in s['proof']if r['rule']=='GEN')['args'][0]=next(j for j,t in enumerate(c['terms'])if t==['NUM',27])
  else:j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
  reject(c,f'outer{index}_{mode}',replay)
for index in range(97,101):
 c=copy.deepcopy(certs['helpers']);c['templates'][index]['output']=c['templates'][index-1]['output'];reject(c,f'helper{index}_endpoint',replay)
for index in(99,100):
 c=copy.deepcopy(certs['helpers']);del c['templates'][index]['disequalities'][2];reject(c,f'helper{index}_guard',replay)
for tag,packet,fn in [('Compose',L,check),('Fun',FL,fcheck)]:
 for mode in('pin','output','HYP','SUBST','selfMP','reverse_child','bad_export'):
  c=copy.deepcopy(packet)
  if mode=='pin':c['parent_pins'][next(iter(c['parent_pins']))]='0'*64
  elif mode=='output':c['output']=c['definitions']['CanonicalCompose9402'if tag=='Compose'else'CanonicalC1OutputFun27X17Z21']
  elif mode in('HYP','SUBST'):c['proof'][0]['rule']=mode
  elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
  elif mode=='reverse_child':c['proof'][1]['export']='c1ComposeOutputAppCanonicalToOld'if tag=='Compose'else'oldC1OutputTotal27X17ToCanonicalTotal'
  else:c['proof'][0]['export']='assumed_alias'
  reject(c,tag+'_'+mode,fn)
for idx in(13,20):
 c=copy.deepcopy(L);c['proof'][idx]['args'][0]=next(j for j,t in enumerate(c['terms'])if t==['NUM',33]);reject(c,'Compose_GEN'+str(idx),check)
for name in('c1ComposeIntermediateCanonicalToOld','c1ComposeCanonicalDomain29ToOld','c1ComposeCanonicalDomain30ToOld','c1ComposeBothOuterBinders'):
 c=copy.deepcopy(L);next(r for r in c['proof']if r.get('export')==name)['rule']='HYP';reject(c,'Compose_unpaid_'+name,check)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_COMPLETE_C1_COMPOSE_AND_OUTPUT_FUN_PASS','checker_sha256':hashlib.sha256(CHECKER.read_bytes()).hexdigest(),'source_decoder_sha256':REFPIN,'native_reader_sha256':RP,'compose_link_sha256':LP,'compose_note_sha256':NOTE,'fun_link_sha256':FLP,'fun_note_sha256':FN,'source_sha256':SP,'old_witness_sha256':OP,'compose_parent_pins':pins,'fun_parent_pins':fpins,'first_outer_pin':FP,'replayed_templates':{k:len(v)for k,v in verified.items()},'old_Compose_Fun':[32530,34205],'actual_Compose_Fun':[9402,9385],'Compose_roles':{'output':27,'first':23,'second':25},'outer_binders':[[6,29],[7,30]],'intermediate_binder':[33,31],'Compose_free_labels':[1,23,25,27],'Fun_free_labels':[1,17,21,27],'compose_rows':27,'fun_rows':5,'Compose_GEN_rows':gens,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact full Compose32530->9402 and separate Fun34205->9385. No shared-witness assembly, P/U, full C1/X0, arithmetic resource bound or kernel claim.'}
assert report['seconds']<25
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with(OWN/'c1-compose-fun-independent-check.json').open('xb')as f:f.write(raw)
print(json.dumps(report,indent=2))
