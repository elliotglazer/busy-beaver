"""Two separate bounded native children for modular reverse U-input Gamma1."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,json,hashlib,time,sys
OUT=Path(__file__).resolve().parent;seed=OUT/'setup_native_u_ps_gamma1.py';SPIN='95acc7ceabf6590fbe88eb6f85d9016c6097a7ef8e0593648666fb6c92e0b42e';assert hashlib.sha256(seed.read_bytes()).hexdigest()==SPIN
ctx={'__file__':str(seed)};exec(compile(seed.read_text().split('\ntry:\n')[0],str(seed),'exec'),ctx);g=ctx['g'];start=time.monotonic();g['start']=start;g['START']=start;g['steps'].clear();kind=sys.argv[1];assert kind=='outer'
if kind=='outer':
 A=ctx['old'];ren={12:28,21:29,22:30,23:31};moves={}
 @lru_cache(None)
 def move(a):
  if a[0]in('F','R'):return a
  if a[0]=='I':return('I',move(a[1]),move(a[2]))
  assert a[0]=='Q';x,b=a[1:];y=ren.get(x,x)
  if y!=x:
   assert y not in g['fv'](b)-{x};moves[x]=moves.get(x,0)+1;b=g['subst'](b,x,y)
  return('Q',y,move(b))
 B0=move(A);assert moves=={x:1 for x in ren}
 # Member6/7 also bind inside Well. Change ONLY the actual Filter's two
 # outer member binders, preserving every other internal old binder.
 oldfilter=ctx['parts'](B0,(28,29,30,31,6,7))['Filter']
 assert oldfilter[0:2]==('Q',6)
 body32=g['subst'](oldfilter[2],6,32);assert body32[0]=='I' and body32[2][0:2]==('Q',7)
 newfilter=('Q',32,('I',body32[1],('Q',33,g['subst'](body32[2][2],7,33))))
 @lru_cache(None)
 def replace(a):
  if a==oldfilter:return newfilter
  if a[0]in('F','R'):return a
  if a[0]=='I':return('I',replace(a[1]),replace(a[2]))
  return('Q',a[1],replace(a[2]))
 B=replace(B0);assert g['fv'](A)==g['fv'](B)=={1,26}
 assert ctx['parts'](B,(28,29,30,31,32,33))['Filter']==newfilter
 name='alignedMemberOuterOldUPGamma1ToOriginalOldGamma1';defs=['OriginalOldGamma1At26','AllOuterMemberAlignedOldGamma1'];note='Paid reverse alpha for six old-syntax binders; unchanged old Well/App/D body. No actual Gamma1 definition conversion.'
else:
 A=g['subst'](g['subst'](ctx['pa']['WellOutput'],22,30),23,31);B=ctx['pb']['WellOutput'];assert g['fv'](A)==g['fv'](B)=={1,30,31};assert B==g['parse'](ctx['S'],10861)
 name='actual10861ToOldWell30Support31';defs=['OldWell30Support31','ActualWell10861'];note='Reverse exact output-Well child for U-input Gamma1; old role substitution defines the local conclusion, not a native inference.'
try:
 proof=g['align_one'](B,A);terms,nodes=g['terms'],g['nodes'];a,b=g['enc'](A),g['enc'](B);assert nodes[proof][2]==g['I'](b,a)
 sc=g['export'](name,(),proof,[list(p)for p in sorted(g['required'](proof))])
 for x,y in sc['disequalities']:assert terms[x][0]==terms[y][0]=='NUM'and terms[x][1]!=terms[y][1]
 cert={**g['base'],'format':'native-u-ps-gamma1-'+kind+'-v1','templates':g['prefix']['templates']+[sc],'roots':[name],'parent_certificate_sha256':g['INPUTS']['parent'][1],'source_witness_sha256':g['INPUTS']['old'][1],'full_x0_sha256':g['INPUTS']['source'][1],'definitions':dict(zip(defs,(a,b))),'meaning':note,'source_Gamma1_terms':[6649,11556]}
 if kind=='outer':cert['outer_binder_map']=ren;cert['filter_only_member_map']={6:32,7:33}
 rp=OUT.parents[2]/'lanes/logical-basis/bb195-metatheory/check-native-library-q218.py';assert hashlib.sha256(rp.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
 for st in ast.parse(rp.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  body.append(st)
 env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];done,_,_,counts=replay(cert);assert len(done)==98 and not counts.get('CODE_ALIAS_R00',0)
 negative=[]
 for mode in ('reverse','drop_input','HYP','SUBST','selfMP','GEN_forward','guard_first','guard_last'):
  assert time.monotonic()-start<25;c=copy.deepcopy(cert);s=c['templates'][-1];ts=c['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
  def term(*z):
   if z not in ix:ix[z]=len(ts);ts.append(list(z))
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
 p=OUT/('native-u-ps-gamma1-'+kind+'-certificate.json');assert not p.exists();p.write_bytes(raw)
 report={'status':'GAMMA1_MODULAR_CHILD_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW','kind':kind,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'root':name,'rows':len(sc['proof']),'guards':len(sc['disequalities']),'templates':len(done),'negative_controls':negative}
except(AssertionError,RecursionError)as e:report={'status':'BOUNDED_STOP_NO_CHILD_CERTIFICATE','kind':kind,'error':str(e)}
report.update({'utc':datetime.now(timezone.utc).isoformat(),'seconds':time.monotonic()-start,'terms':len(g['terms']),'nodes':len(g['nodes']),'alignment_steps':dict(g['steps']),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()})
p=OUT/('native-u-ps-gamma1-'+kind+'-generation.json');assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
