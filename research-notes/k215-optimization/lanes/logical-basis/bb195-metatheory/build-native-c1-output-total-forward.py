"""One bounded native old-to-canonical Total leaf for actual C1 output Fun."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,hashlib,json,copy,time
OUT=Path(__file__).resolve().parent;W=OUT.parents[2];K=W/'lanes/k-schema/viable-alternative'
setup=K/'build_native_actual_c1_compose_output.py';SETUP='047567bd1289c4c2d2da0c25e7ee03a1423386fdaa9c6005ef7631af3da18f1a'
assert hashlib.sha256(setup.read_bytes()).hexdigest()==SETUP
g={'__file__':str(setup)};exec(compile(setup.read_text().split('\ntry:\n')[0],str(setup),'exec'),g)
start=time.monotonic();g['START']=start;g['steps'].clear()
oldfun,newfun=g['fun'],g['newFun'];assert(oldfun,newfun)==(34205,9385)
oldr,oldt=g['split_and'](g['witness'],oldfun);newr,newt=g['split_and'](g['source'],newfun)
assert (oldr,oldt,newr,newt)==(34179,34202,9350,9382)
A=g['parse'](g['witness'],oldt);B=g['parse'](g['source'],newt)
assert g['fv'](A)==g['fv'](B)=={1,17,27}
def total_shape(a,x,y,z,probe):
 def both(c):
  assert c[0]=='I'and c[2]==('F',)and c[1][0]=='I';aa,nb=c[1][1:];assert nb[0]=='I'and nb[2]==('F',);return aa,nb[1]
 assert a[0:2]==('Q',x)and a[2][0]=='I';dx,c=a[2][1:];assert c[0]=='I';source,ex=c[1:]
 assert ex[0]=='I'and ex[2]==('F',)and ex[1][0:2]==('Q',y);body=ex[1][2];assert body[0]=='I'and body[2]==('F',)
 dy,rest=both(body[1]);app,unique=both(rest);assert unique[0:2]==('Q',z)and unique[2][0]=='I';dz,c=unique[2][1:];assert c[0]=='I';other,eq=c[1:]
 assert g['fv'](dx)=={1,x}and g['fv'](dy)=={1,y}and g['fv'](dz)=={1,z}
 assert g['fv'](source)=={1,17,x}and g['fv'](app)=={1,27,x,y}and g['fv'](other)=={1,27,x,z}
 assert eq==g['nb'](probe,z,y)
 return {'binders':[x,y,z],'probe':probe,'source':source,'app':app,'other':other,'Nb':eq}
oldshape=total_shape(A,6,7,13,100);newshape=total_shape(B,29,30,31,4096)
try:
 proof=g['align_one'](A,B);nodes,terms=g['nodes'],g['terms'];ea,eb=g['enc'](A),g['enc'](B);assert nodes[proof][2]==g['I'](ea,eb)
 sc=g['export']('oldC1OutputTotal27X17ToCanonicalTotal',(),proof,[list(p)for p in sorted(g['required'](proof))])
 for a,b in sc['disequalities']:assert terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]
 cert={**g['base'],'format':'native-c1-output-total-forward-v1','templates':g['prefix']['templates']+[sc],'roots':[sc['name']],'parent_certificate_sha256':g['PIN'],'source_witness_sha256':'4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86','full_x0_sha256':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','old_output_Fun_source_term':oldfun,'actual_output_Fun_source_term':newfun,'old_Total_source_term':oldt,'actual_Total_source_term':newt,'separate_old_Range_source_term':oldr,'separate_actual_Range_source_term':newr,'definitions':{'OldC1OutputTotal27X17':ea,'CanonicalC1OutputTotal27X17':eb},'meaning':'Exact forward native Total34202 to Total9382 inside actual supplied old Fun34205 and literal Fun9385, graph27/source17. Chosen y and full Nb uniqueness retained. Range and full Fun require separate reviewed assembly.'}
 rp=OUT/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
 body=[]
 for st in ast.parse(rp.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  body.append(st)
 env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];done,_,_,counts=replay(cert)
 assert len(done)==98 and not counts.get('CODE_ALIAS_R00',0)
 negative=[]
 for mode in ('reverse_endpoint','drop_input','claim_full_Fun','replace_with_Range','HYP','unpaid_SUBST','selfMP','GEN_forward','GEN_graph27','reverse_probe','guard_first','guard_middle','guard_last'):
  assert time.monotonic()-start<25;c=copy.deepcopy(cert);s=c['templates'][-1];ts=c['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
  def term(*z):
   if z not in ix:ix[z]=len(ts);ts.append(list(z))
   return ix[z]
  def imp_source(src,j):
   @lru_cache(None)
   def go(k):
    t=src['terms'][k];return term(*t)if t[0]=='NUM'else term(t[0],go(t[1]),go(t[2]))
   return go(j)
  if mode=='reverse_endpoint':s['output']=term('I',eb,ea);s['proof'][s['endpoint']]['formula']=s['output']
  elif mode=='drop_input':s['output']=eb
  elif mode in('claim_full_Fun','replace_with_Range'):
   x,y=(oldfun,newfun)if mode=='claim_full_Fun'else(oldr,newr);s['output']=term('I',imp_source(g['witness'],x),imp_source(g['source'],y));s['proof'][s['endpoint']]['formula']=s['output']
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
 p=OUT/'native-c1-output-total-forward-certificate.json';assert not p.exists();p.write_bytes(raw)
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C1_OUTPUT_TOTAL_FORWARD_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'root_rows':len(sc['proof']),'root_guards':len(sc['disequalities']),'terms':len(terms),'authoring_nodes':len(nodes),'source_fields':{'oldFun':oldfun,'oldRange':oldr,'oldTotal':oldt,'actualFun':newfun,'actualRange':newr,'actualTotal':newt},'old_binders_probe':[[6,7,13],100],'canonical_binders_probe':[[29,30,31],4096],'alignment_steps':dict(g['steps']),'negative_controls':negative,'seconds':time.monotonic()-start,'scope':cert['meaning']}
except(AssertionError,RecursionError)as e:
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_STOP_NO_CERTIFICATE','error':str(e),'seconds':time.monotonic()-start,'terms':len(g['terms']),'authoring_nodes':len(g['nodes'])}
report['generator_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest();report['setup_sha256']=SETUP
p=OUT/'native-c1-output-total-forward-generation.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
