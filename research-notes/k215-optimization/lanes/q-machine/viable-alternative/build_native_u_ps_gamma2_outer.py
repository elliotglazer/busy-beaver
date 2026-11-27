"""Two separate bounded native children for modular reverse U-input Gamma2."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,json,hashlib,time,sys
OUT=Path(__file__).resolve().parent;seed=OUT/'setup_native_u_ps_gamma2.py';SPIN='e252ae65055884a1816b53a6affddb1ee0e07f20ad282b6109ef332dd351f24d';assert hashlib.sha256(seed.read_bytes()).hexdigest()==SPIN
ctx={'__file__':str(seed)};exec(compile(seed.read_text().split('\ntry:\n')[0],str(seed),'exec'),ctx);g=ctx['g'];start=time.monotonic();g['start']=start;g['START']=start;g['steps'].clear();kind=sys.argv[1];assert kind=='outer'
A=ctx['old'];B=ctx['member_middle'];ren=ctx['ren']
name='alignedMemberOuterOldUPGamma2ToOriginalOldGamma2';defs=['OriginalOldGamma2At26','AllOuterMemberAlignedOldGamma2'];note='Paid reverse alpha of six outer binders plus two Filter-only member binders in exact deep Gamma2. Old Well/App/D definitions retained. No canonical definition conversion.'

try:
 proof=g['align_one'](B,A);terms,nodes=g['terms'],g['nodes'];a,b=g['enc'](A),g['enc'](B);assert nodes[proof][2]==g['I'](b,a)
 sc=g['export'](name,(),proof,[list(p)for p in sorted(g['required'](proof))])
 for x,y in sc['disequalities']:assert terms[x][0]==terms[y][0]=='NUM'and terms[x][1]!=terms[y][1]
 cert={**g['base'],'format':'native-u-ps-gamma2-'+kind+'-v1','templates':g['prefix']['templates']+[sc],'roots':[name],'parent_certificate_sha256':g['INPUTS']['parent'][1],'source_witness_sha256':g['INPUTS']['old'][1],'full_x0_sha256':g['INPUTS']['source'][1],'definitions':dict(zip(defs,(a,b))),'meaning':note,'source_Gamma2_terms':[6716,11727]}
 if kind=='outer':cert['outer_binder_map']=ren;cert['filter_only_member_map']={6:34,7:35}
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
 p=OUT/('native-u-ps-gamma2-'+kind+'-certificate.json');assert not p.exists();p.write_bytes(raw)
 report={'status':'GAMMA2_MODULAR_CHILD_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW','kind':kind,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'root':name,'rows':len(sc['proof']),'guards':len(sc['disequalities']),'templates':len(done),'negative_controls':negative}
except(AssertionError,RecursionError)as e:report={'status':'BOUNDED_STOP_NO_CHILD_CERTIFICATE','kind':kind,'error':str(e)}
report.update({'utc':datetime.now(timezone.utc).isoformat(),'seconds':time.monotonic()-start,'terms':len(g['terms']),'nodes':len(g['nodes']),'alignment_steps':dict(g['steps']),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()})
p=OUT/('native-u-ps-gamma2-'+kind+'-generation.json');assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
