"""Two separate bounded finite native suppliers for output-PT Gamma7."""
from pathlib import Path
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,sys
H=Path(__file__).resolve().parent;p=H/'setup-native-u-output-pt-gamma7.py';SETUPPIN='e83194ef43507d27b9b6fdb06cd681fac6512b06dff659e6b99f15c3c7f8dc7c';assert hashlib.sha256(p.read_bytes()).hexdigest()==SETUPPIN
e={'__file__':str(p)};exec(compile(p.read_text(encoding='utf-8-sig'),str(p),'exec'),e);g=e['g'];START=time.monotonic();g['start']=START;g['START']=START;g['steps'].clear()
kind=sys.argv[1];assert kind=='outer'
if kind=='outer':A,B=e['old'],e['middle'];name='oldOutputPTGamma7ToOuterMemberAligned';defs=['OriginalOutputPTGamma7At28','OuterMemberAlignedOldOutputGamma7']
else:A,B=e['wo'],e['pb']['WellOutput'];name='oldWell32Support33ToActual11618';defs=['OldWell32Support33','ActualWell11618']
try:
 proof=g['align_one'](A,B);terms,nodes=g['terms'],g['nodes'];a,b=g['enc'](A),g['enc'](B);assert nodes[proof][2]==g['I'](a,b)
 sc=g['export'](name,(),proof,[list(x)for x in sorted(g['required'](proof))])
 assert all(terms[x][0]==terms[y][0]=='NUM'and terms[x][1]!=terms[y][1]for x,y in sc['disequalities'])
 cert={**g['base'],'format':'native-output-pt-gamma7-'+kind+'-v1','templates':g['prefix']['templates']+[sc],'roots':[name],'parent_certificate_sha256':g['INPUTS']['parent'][1],'whole_witness_sha256':g['INPUTS']['old'][1],'full_x0_sha256':g['INPUTS']['source'][1],'PT_intake_sha256':e['INTAKEPIN'],'paid_outer_U_sha256':e['UPIN'],'definitions':dict(zip(defs,[a,b])),'actual_PT_P0_Gamma7':[13164,13158,12862],'old_P0_Gamma7':[7385,7015],'paid_old_PT':1214,'whole_substitution':[17,28],'meaning':'Exact finite '+kind+' supplier for forward output-PT Gamma7; no full Gamma7/PT/U or kernel claim.'}
 if kind=='outer':cert['outer_binder_map']=e['outer_binders'];cert['filter_only_member_map']=e['filter_members']
 rp=e['W']/'lanes/logical-basis/bb195-metatheory/check-native-library-q218.py';assert hashlib.sha256(rp.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
 for st in ast.parse(rp.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  body.append(st)
 re={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),re);replay=re['ns']['replay'];done,_,_,counts=replay(cert);assert len(done)==98 and not counts.get('CODE_ALIAS_R00',0)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<=3*1048576,('artifact cap',len(raw))
 negative=[]
 for mode in('reverse','false','HYP','SUBST','selfMP','forwardGEN','guard_first','guard_middle','guard_last'):
  assert time.monotonic()-START<25;c=copy.deepcopy(cert);s=c['templates'][-1]
  if mode=='reverse':s['output']=g['I'](b,a)
  elif mode=='false':s['output']=g['F']
  elif mode in('HYP','SUBST'):s['proof'][0]['rule']=mode
  elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
  elif mode=='forwardGEN':next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
  else:j={'guard_first':0,'guard_middle':len(s['disequalities'])//2,'guard_last':len(s['disequalities'])-1}[mode];del s['disequalities'][j]
  try:replay(c)
  except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(mode)
  else:raise AssertionError(('corrupt native accepted',mode))
 assert time.monotonic()-START<25 and len(terms)<50000 and len(nodes)<50000
 with(H/f'native-u-output-pt-gamma7-{kind}-certificate.json').open('xb')as f:f.write(raw)
 report={'status':'OUTPUT_PT_GAMMA7_NATIVE_CHILD_PASS_PENDING_INDEPENDENT_REVIEW','kind':kind,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'root_rows':len(sc['proof']),'root_guards':len(sc['disequalities']),'negative_controls':negative}
except(AssertionError,RecursionError)as ex:report={'status':'BOUNDED_STOP_NO_PT_GAMMA7_CHILD','kind':kind,'error':str(ex)}
report.update({'utc':datetime.now(timezone.utc).isoformat(),'seconds':time.monotonic()-START,'terms':len(g['terms']),'nodes':len(g['nodes']),'steps':dict(g['steps']),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'setup_sha256':SETUPPIN})
with(H/f'native-u-output-pt-gamma7-{kind}-generation.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
