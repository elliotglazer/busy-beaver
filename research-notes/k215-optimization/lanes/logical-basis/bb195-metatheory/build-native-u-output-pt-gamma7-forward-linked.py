"""Finite native complete forward output-PT Gamma7, exact common scope."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,hashlib,json,copy,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';M=W/'lanes/logical-basis/bb195-metatheory';Q=W/'lanes/q-machine/viable-alternative';start=time.monotonic()
p=H/'setup-native-u-output-pt-gamma7.py';SETUPPIN='e83194ef43507d27b9b6fdb06cd681fac6512b06dff659e6b99f15c3c7f8dc7c';assert hashlib.sha256(p.read_bytes()).hexdigest()==SETUPPIN
ctx={'__file__':str(p)};exec(compile(p.read_text(encoding='utf-8-sig'),str(p),'exec'),ctx)
helper=E/'build_native_u_ps_gamma0_reverse_linked.py';HELPERPIN='07bc1208cd4db6163b6ec7bef47aaded8e4281f402e507d7328e98c63fd5ae55';assert hashlib.sha256(helper.read_bytes()).hexdigest()==HELPERPIN
# Reuse only bounded native CALL/MP/GEN authoring functions, not source setup or proof rows.
names={'load','t','ci','ai','native','call','mp','gen','compose','register','prove'}
exec(compile(ast.Module(body=[n for n in ast.parse(helper.read_text(encoding='utf-8-sig')).body if isinstance(n,ast.FunctionDef)and n.name in names],type_ignores=[]),str(helper),'exec'),globals())
spec={
 'outer':(H/'native-u-output-pt-gamma7-outer-certificate.json','194f60fa96e24df6355d8be69a3e22c203965f97c3e18bdda3127e8f818ab6b1'),
 'well_output':(Q/'native-u-output-pt-gamma0-well-certificate.json','bf918273fd4d117c013efc1febcbe45afb4e4e30b6dfcdf2422bc48e1000ab1f'),
 'well_param':(M/'native-u-ps-gamma6-well-certificate.json','5c4bbd2a8e7c55b26c1b4c21d6785bb4198c18f90d98c1014395bc94e76e586b'),
 'app':(M/'native-u-ps-gamma8-app-certificate.json','bc99caf62ab30c9f0c0f45ed7eed14cc7600c3c1019342adf88f3d261cc7cb6d'),
 'diagonal':(H/'native-u-output-pt-gamma7-diagonal-app-certificate.json','db740bfedf905cb91faa48eb87b166693b5cf871733f6615a58ceb9a921379ea'),
 'domains':(Q/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
 'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
certs={k:load(*v)for k,v in spec.items()};rp=M/'check-native-library-q218.py';assert hashlib.sha256(rp.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
e={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),e);replay=e['ns']['replay'];verified={}
for alias,c in certs.items():
 assert time.monotonic()-start<25 and not any(r['rule']in('HYP','SUBST','CODE_ALIAS_R00')for sc in c['templates']for r in sc['proof'])
 verified[alias],_,_,_=replay(c)
terms=[];pool={};rows=[];leaves={}
old,new,middle=ai(ctx['old']),ai(ctx['new']),ai(ctx['middle'])
assert ci(ctx['S'],12862)==new and ci(certs['outer'],certs['outer']['definitions']['OriginalOutputPTGamma7At28'])==old and ci(certs['outer'],certs['outer']['definitions']['OuterMemberAlignedOldOutputGamma7'])==middle
register('well_param','actual10861ToOldWell30Support31');register('well_output','oldWell32Support33ToActual11618')
for value in(28,32):
 for name in certs['app']['roots']:register('app',name,(t('NUM',value),))
for name in certs['diagonal']['roots']:register('diagonal',name,(t('NUM',30),))
assert native('diagonal','outputPTGamma7DiagonalOldToActual',(t('NUM',30),))==t('I',ai(ctx['pm']['ParameterApp']),ai(ctx['pb']['ParameterApp']))
assert native('diagonal','outputPTGamma7DiagonalActualToOld',(t('NUM',30),))==t('I',ai(ctx['pb']['ParameterApp']),ai(ctx['pm']['ParameterApp']))
for value in range(30,36):
 for name in('domainProbe2ToFresh','domainFreshToProbe2'):register('domains',name,(t('NUM',value),t('NUM',value+1)))
p=call('outer','oldOutputPTGamma7ToOuterMemberAligned');q=prove(middle,new);last=compose(p,q);out=t('I',old,new);assert rows[last]['formula']==out
pins={k:v[1]for k,v in spec.items()};defs={'OriginalOutputPTGamma7At28':old,'OuterMemberAlignedOldOutputGamma7':middle,'ActualOutputPTGamma7_12862':new}
link={'format':'native-u-output-pt-gamma7-forward-linked-v1','parent_pins':pins,'terms':terms,'proof':rows,'endpoint':last,'output':out,'definitions':defs,'source_pins':{'full_x0':ctx['g']['INPUTS']['source'][1],'whole_witness':ctx['g']['INPUTS']['old'][1],'paid_outer_U':ctx['UPIN'],'PT_intake':ctx['INTAKEPIN']},'actual_PT_P0_Gamma7':[13164,13158,12862],'old_P0_Gamma7':[7385,7015],'paid_old_PT':1214,'whole_substitution':[17,28],'meaning':'Exact eighth conjunct of whole capture-safe S(oldP0_7385,17,28) implies output-PT actual12862, free28. Seven replayed native parents include paid four-outer/two-member Alpha and forward output Well. No wholePT/U or kernel claim.'}
def check(c):
 assert c['format']==link['format']and c['parent_pins']==pins and c['terms']==terms and c['definitions']==defs
 assert c['source_pins']==link['source_pins']and c['actual_PT_P0_Gamma7']==[13164,13158,12862]and c['old_P0_Gamma7']==[7385,7015]and c['paid_old_PT']==1214 and c['whole_substitution']==[17,28]
 done=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':f=native(r['parent'],r['export'],r['args'])
  elif r['rule']=='MP':a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;z=terms[done[a]];assert z[0]=='I'and z[1]==done[b];f=z[2]
  else:assert r['rule']=='GEN';z,p=r['args'];assert type(p)is int and 0<=p<j and terms[z][0]=='NUM';f=t('Q',z,done[p])
  assert f==r['formula'];done.append(f)
 assert c['endpoint']==len(done)-1 and done[-1]==c['output']==out
check(link);negative=[]
for mode in('wrong_pin','PS_scope','shallow_scope','wrong_paid_PT','wrong_substitution','reverse','HYP','SUBST','selfMP','forwardGEN','wrongGEN','wrong_Well','wrong_App_row','forbidden_App5','forbidden_App36'):
 c=copy.deepcopy(link)
 if mode=='wrong_pin':c['parent_pins']['app']='0'*64
 elif mode=='PS_scope':c['actual_PT_P0_Gamma7']=[12236,12230,11524]
 elif mode=='shallow_scope':c['actual_PT_P0_Gamma7']=[11490,11484,10767]
 elif mode=='wrong_paid_PT':c['paid_old_PT']=1163
 elif mode=='wrong_substitution':c['whole_substitution']=[17,26]
 elif mode=='reverse':c['output']=t('I',new,old)
 elif mode in('HYP','SUBST'):c['proof'][0]['rule']=mode
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='forwardGEN':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=len(c['proof'])
 elif mode=='wrongGEN':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=t('NUM',28)
 elif mode=='wrong_Well':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='well_param')['parent']='well_output'
 else:
  value={'wrong_App_row':30,'forbidden_App5':5,'forbidden_App36':36}[mode]
  next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='app')['args'][0]=t('NUM',value)
 try:check(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(mode)
 else:raise AssertionError(('accepted link corruption',mode))
for name,value in(('wrong_diagonal_row',32),('forbidden_diagonal5',5),('forbidden_diagonal36',36)):
 c=copy.deepcopy(link);next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='diagonal')['args'][0]=t('NUM',value)
 try:check(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
 else:raise AssertionError(('accepted diagonal corruption',name))
raw=(json.dumps(link,separators=(',',':'))+'\n').encode();assert len(raw)<=3*1048576 and time.monotonic()-start<25 and len(terms)<50000 and len(rows)<50000
with(H/'native-u-output-pt-gamma7-forward-linked-certificate.json').open('xb')as f:f.write(raw)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'FORWARD_OUTPUT_PT_GAMMA7_FINITE_NATIVE_LINK_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'rows':len(rows),'terms':len(terms),'parent_pins':pins,'parent_templates':{k:len(v)for k,v in verified.items()},'negative_controls':negative,'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'setup_sha256':SETUPPIN,'helper_source_sha256':HELPERPIN,'scope':link['meaning']}
with(H/'native-u-output-pt-gamma7-forward-linked-generation.json').open('x',encoding='utf-8')as f:f.write(json.dumps(r,indent=2)+'\n')
print(json.dumps(r,indent=2))
