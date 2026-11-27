"""Bounded reverse outer/filter native alpha children for deep U-input Gamma9."""
from pathlib import Path
from datetime import datetime,timezone
import ast,hashlib,json,copy,time,sys
H=Path(__file__).resolve().parent;setup=H/'setup_native_u_ps_gamma9.py';assert hashlib.sha256(setup.read_bytes()).hexdigest()=='285f9b5c83cf6e7b0ae5fbfe772f65043c65efe8a0ef127df05782dfa4ec8a03'
ctx={'__file__':str(setup)};exec(compile(setup.read_text(encoding='utf-8-sig'),str(setup),'exec'),ctx)
g=ctx['g'];kind=sys.argv[1];assert kind in('outer','filter');start=time.monotonic();g['start']=start;g['START']=start;g['steps'].clear()
if kind=='outer':
 A,B=ctx['old'],ctx['middle'];names=('OriginalOldGamma9At26','OuterAlignedOldGamma9');name='outerAlignedOldUPGamma9ToOriginalOldGamma9'
else:
 A,B=ctx['oldfilter'],ctx['partial'];names=('OuterAlignedOldGamma9Filter','MembersInnerAlignedOldGamma9Filter');name='membersInnerAlignedOldUPGamma9FilterToOuterAlignedFilter'
try:
 p=g['align_one'](B,A);a,b=g['enc'](A),g['enc'](B);assert g['nodes'][p][2]==g['I'](b,a)
 sc=g['export'](name,(),p,[list(z)for z in sorted(g['required'](p))]);ts=g['terms']
 for x,y in sc['disequalities']:assert ts[x][0]==ts[y][0]=='NUM'and ts[x][1]!=ts[y][1]
 cert={**g['base'],'format':'native-u-ps-gamma9-'+kind+'-v1','terms':ts,'templates':g['prefix']['templates']+[sc],'roots':[name],'parent_certificate_sha256':g['INPUTS']['parent'][1],'source_witness_sha256':g['INPUTS']['old'][1],'full_x0_sha256':g['INPUTS']['source'][1],'definitions':dict(zip(names,(a,b))),'source_Gamma9_terms':[7244,12144],'actual_PS_P0':[12236,12230],'meaning':'Paid reverse '+kind+' alpha only for exact deep U-input Gamma9. Outer B3->30 repairs inner30 to101; filter then moves only member6/7 and inner101 to34/35/36. Native proof replay required; no general substitution rule or fullGamma9/P/U claim.'}
 rp=H.parents[2]/'lanes/logical-basis/bb195-metatheory/check-native-library-q218.py';assert hashlib.sha256(rp.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
 for st in ast.parse(rp.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  body.append(st)
 env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];done,_,_,counts=replay(cert);assert len(done)==98 and not counts.get('CODE_ALIAS_R00',0)
 negative=[]
 for mode in('reverse','drop_input','HYP','SUBST','selfMP','GEN_forward','guard_first','guard_last'):
  assert time.monotonic()-start<25;c=copy.deepcopy(cert);s=c['templates'][-1];ix={tuple(t):j for j,t in enumerate(c['terms'])}
  def term(*z):
   if z not in ix:ix[z]=len(c['terms']);c['terms'].append(list(z))
   return ix[z]
  if mode=='reverse':s['output']=term('I',a,b);s['proof'][s['endpoint']]['formula']=s['output']
  elif mode=='drop_input':s['output']=a
  elif mode in('HYP','SUBST'):s['proof'][0]['rule']=mode
  elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
  elif mode=='GEN_forward':next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
  else:del s['disequalities'][0 if mode=='guard_first'else -1]
  try:replay(c)
  except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(mode)
  else:raise AssertionError(('accepted corruption',mode))
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-start<25
 p=H/('native-u-ps-gamma9-'+kind+'-certificate.json');assert not p.exists();p.write_bytes(raw)
 report={'status':'DEEP_GAMMA9_MODULAR_CHILD_NATIVE_PASS_PENDING_REVIEW','kind':kind,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'root':name,'rows':len(sc['proof']),'guards':len(sc['disequalities']),'templates':len(done),'negative_controls':negative}
except(AssertionError,RecursionError)as e:
 import traceback
 report={'status':'BOUNDED_STOP_NO_CHILD_CERTIFICATE','kind':kind,'error':str(e),'trace':[(x.name,x.lineno)for x in traceback.extract_tb(e.__traceback__)[-4:]]}
report.update({'utc':datetime.now(timezone.utc).isoformat(),'seconds':time.monotonic()-start,'terms':len(g['terms']),'nodes':len(g['nodes']),'steps':dict(g['steps']),'setup_sha256':hashlib.sha256(setup.read_bytes()).hexdigest(),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'old_source_fields':ctx['oldparts'],'actual_source_fields':ctx['newparts']})
p=H/('native-u-ps-gamma9-'+kind+'-generation.json');assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
