"""One bounded native old-to-canonical Range leaf for actual C1 output Fun."""
from pathlib import Path
from datetime import datetime,timezone
import ast,hashlib,json,copy,time
OUT=Path(__file__).resolve().parent;W=OUT.parents[2];K=W/'lanes/k-schema/viable-alternative'
setup=K/'build_native_actual_c1_compose_output.py';SETUP='047567bd1289c4c2d2da0c25e7ee03a1423386fdaa9c6005ef7631af3da18f1a'
assert hashlib.sha256(setup.read_bytes()).hexdigest()==SETUP
# Load only the pinned bounded authoring setup and exact source walks. Its
# attempted monolithic proof and all writes are after the excluded try block.
g={'__file__':str(setup)};exec(compile(setup.read_text().split('\ntry:\n')[0],str(setup),'exec'),g)
start=time.monotonic();g['START']=start;g['steps'].clear()
oldfun,newfun=g['fun'],g['newFun'];assert(oldfun,newfun)==(34205,9385)
oldr,oldt=g['split_and'](g['witness'],oldfun);newr,newt=g['split_and'](g['source'],newfun)
A=g['parse'](g['witness'],oldr);B=g['parse'](g['source'],newr)
assert g['fv'](A)==g['fv'](B)=={1,17,21,27}
# Check the Range shape and exact source/target class roles before authoring.
def range_shape(a,x,y):
 assert a[0:2]==('Q',x);dx,rest=a[2][1:];assert a[2][0]=='I'
 assert rest[0:2]==('Q',y) and rest[2][0]=='I';dy,matrix=rest[2][1:]
 assert matrix[0]=='I';app,meet=matrix[1:]
 def both(z):
  assert z[0]=='I'and z[2]==('F',)and z[1][0]=='I';aa,nb=z[1][1:];assert nb[0]=='I'and nb[2]==('F',);return aa,nb[1]
 appx,appy=both(meet)
 assert g['fv'](dx)=={1,x}and g['fv'](dy)=={1,y}
 assert g['fv'](app)=={1,27,x,y}and g['fv'](appx)=={1,17,x}and g['fv'](appy)=={1,21,y}
 return dx,dy,app,appx,appy
range_shape(A,6,7);range_shape(B,29,30)
try:
 proof=g['align_one'](A,B);nodes,terms=g['nodes'],g['terms'];ea,eb=g['enc'](A),g['enc'](B)
 assert nodes[proof][2]==g['I'](ea,eb)
 sc=g['export']('oldC1OutputRange27X17Z21ToCanonicalRange',(),proof,[list(p)for p in sorted(g['required'](proof))])
 for a,b in sc['disequalities']:assert terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]
 cert={**g['base'],'format':'native-c1-output-range-forward-v1','templates':g['prefix']['templates']+[sc],'roots':[sc['name']],'parent_certificate_sha256':g['PIN'],'source_witness_sha256':'4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86','full_x0_sha256':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','old_output_Fun_source_term':oldfun,'actual_output_Fun_source_term':newfun,'old_Range_source_term':oldr,'actual_Range_source_term':newr,'separate_old_Total_source_term':oldt,'separate_actual_Total_source_term':newt,'definitions':{'OldC1OutputRange27X17Z21':ea,'CanonicalC1OutputRange27X17Z21':eb},'meaning':'Exact forward native Range conversion for output h27 from source classX17 to target classZ21, extracted from actual supplied old Fun34205 and literal Fun9385. Total, full Fun, whole witness normalization and C1 remain separate.'}
 rp=OUT/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
 body=[]
 for st in ast.parse(rp.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  body.append(st)
 env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];done,sizes,depths,counts=replay(cert)
 assert len(done)==98 and not counts.get('CODE_ALIAS_R00',0)
 negative=[]
 for mode in ('reverse_endpoint','drop_input','claim_full_Fun','HYP','unpaid_SUBST','selfMP','GEN_forward','GEN_graph27','reverse_probe','guard_first','guard_middle','guard_last'):
  assert time.monotonic()-start<25;c=copy.deepcopy(cert);s=c['templates'][-1];ts=c['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
  def term(*z):
   if z not in ix:ix[z]=len(ts);ts.append(list(z))
   return ix[z]
  if mode=='reverse_endpoint':s['output']=term('I',eb,ea);s['proof'][s['endpoint']]['formula']=s['output']
  elif mode=='drop_input':s['output']=eb
  elif mode=='claim_full_Fun':
   # No whole-Fun statement is a permitted leaf: intentionally change the
   # Range conclusion to an existing, different formula in the same pool.
   s['output']=ea
  elif mode=='HYP':s['proof'][0]['rule']='HYP'
  elif mode=='unpaid_SUBST':s['proof'][0]['rule']='SUBST'
  elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
  elif mode=='GEN_forward':next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
  elif mode=='GEN_graph27':next(r for r in s['proof']if r['rule']=='GEN')['args'][0]=term('NUM',27)
  elif mode=='reverse_probe':
   r=next(r for r in s['proof']if r['rule']=='CALL'and r['args'][0]in('neighborhoodProbe100To4096','neighborhoodProbe4096To100'));r['args'][0]='neighborhoodProbe4096To100'if r['args'][0]=='neighborhoodProbe100To4096'else'neighborhoodProbe100To4096'
  else:del s['disequalities'][{'guard_first':0,'guard_middle':len(s['disequalities'])//2,'guard_last':len(s['disequalities'])-1}[mode]]
  try:replay(c)
  except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(mode)
  else:raise AssertionError(('accepted corruption',mode))
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-start<25
 p=OUT/'native-c1-output-range-forward-certificate.json';assert not p.exists();p.write_bytes(raw)
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C1_OUTPUT_RANGE_FORWARD_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'root_rows':len(sc['proof']),'root_guards':len(sc['disequalities']),'terms':len(terms),'authoring_nodes':len(nodes),'source_fields':{'oldFun':oldfun,'oldRange':oldr,'oldTotal':oldt,'actualFun':newfun,'actualRange':newr,'actualTotal':newt},'alignment_steps':dict(g['steps']),'negative_controls':negative,'seconds':time.monotonic()-start,'scope':cert['meaning']}
except(AssertionError,RecursionError)as e:
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_STOP_NO_CERTIFICATE','error':str(e),'seconds':time.monotonic()-start,'terms':len(g['terms']),'authoring_nodes':len(g['nodes'])}
report['generator_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest();report['setup_sha256']=SETUP
p=OUT/'native-c1-output-range-forward-generation.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
