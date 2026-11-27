"""Bounded exact reverse Gamma6 leaf in actual U input P(S)."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
OUT=Path(__file__).resolve().parent;W=OUT.parents[2];Q=W/'lanes/q-machine/viable-alternative'
seed=Q/'build_native_u_ps_gamma4_reverse.py';PIN='196057688cf34a478e646c1e8eec00665d31eda2c0d2ae9effcc4c831f0641af';assert hashlib.sha256(seed.read_bytes()).hexdigest()==PIN
g={'__file__':str(seed)};exec(compile(seed.read_text().split('\ntry:\n')[0],str(seed),'exec'),g)
start=time.monotonic();g['start']=start;g['START']=start;g['steps'].clear()
O,S=g['old'],g['source'];np,op=g['np'],g['op'];oid,nid=op['Gamma'][6],np['Gamma'][6];assert(oid,nid)==(6941,11894)
old=g['subst'](g['parse'](O,oid),17,26);new=g['parse'](S,nid);assert g['fv'](old)==g['fv'](new)=={1,26}
full=g['subst'](g['parse'](O,7385),17,26);j=full
for _ in range(6):_,j=g['both_ast'](j)
assert g['both_ast'](j)[0]==old
# Exact one-parameter, typed diagonal-domain filter. This pays no inference;
# it checks the intended input/output source formulas before authoring.
def parts(a,labels):
 ar,sr,tr,ts,x,y=labels
 def allD(j,z):assert j[0:2]==('Q',z)and j[2][0]=='I';return j[2][1:]
 def exD(j,z):
  assert j[0]=='I'and j[2]==('F',)and j[1][0:2]==('Q',z);t=j[1][2];assert t[0]=='I'and t[2]==('F',);return g['both_ast'](t[1])
 da,j=allD(a,ar);ds,j=allD(j,sr);assert j[0]=='I';well,j=j[1:];dt,j=exD(j,tr);dst,j=exD(j,ts);wt,fil=g['both_ast'](j)
 dx,j=allD(fil,x);dy,matrix=allD(j,y);fw,bw=g['both_ast'](matrix);assert fw[0]==bw[0]=='I';at,meet=fw[1:];assert bw[1:]==(meet,at);r,diag=g['both_ast'](meet)
 assert g['fv'](at)=={1,tr,x,y}and g['fv'](r)=={1,26,x,y}and g['fv'](diag)=={1,ar,x}
 for d,z in zip((da,ds,dt,dst,dx,dy),(ar,sr,tr,ts,x,y)):assert g['fv'](d)=={1,z}
 return {'WellParam':well,'WellOutput':wt,'Filter':fil,'Matrix':matrix,'AppT':at,'AppR':r,'Diagonal':diag}
pa=parts(old,(12,21,22,23,6,7));pb=parts(new,(28,29,30,31,32,33))
assert pa['Diagonal']==g['subst'](g['parse'](O,6585),7,6)
assert pb['Diagonal']==g['subst'](g['parse'](S,10931),33,32)
try:
 proof=g['align_one'](new,old);terms,nodes=g['terms'],g['nodes'];en,eo=g['enc'](new),g['enc'](old);assert nodes[proof][2]==g['I'](en,eo)
 sc=g['export']('actualUPSourceGamma6ToAlignedOldGamma6',(),proof,[list(p)for p in sorted(g['required'](proof))])
 for a,b in sc['disequalities']:assert terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]
 cert={**g['base'],'format':'native-u-ps-deeper-gamma6-reverse-v1','templates':g['prefix']['templates']+[sc],'roots':[sc['name']],'parent_certificate_sha256':g['INPUTS']['parent'][1],'old_witness_sha256':g['INPUTS']['old'][1],'definition_source_sha256':g['INPUTS']['source'][1],'actual_U_source_term':13199,'actual_PS_source_term':12236,'actual_P0_source_term':12230,'actual_Gamma6_source_term':nid,'old_P_source_term':7436,'old_P0_source_term':7385,'old_Gamma6_source_term':oid,'definitions':{'ActualUPSourceGamma6':en,'AlignedOldGamma6At26':eo},'meaning':'Closed reverse native Gamma6 at U input PS12236: literal11894 to the seventh oldP0 conjunct6941 after capture-safe17-to26 alignment. Includes typed parameter, output and diagonal App(A,x,x). No whole P/U or outer P alpha claim.'}
 rp=OUT/'check-native-library-q218.py';body=[]
 for st in ast.parse(rp.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  body.append(st)
 env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];done,_,_,counts=replay(cert);assert len(done)==98 and not counts.get('CODE_ALIAS_R00',0)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576,('artifact cap',len(raw))
 negative=[]
 for mode in ('forward','drop_input','HYP','unpaid_SUBST','selfMP','GEN_forward','GEN_source26','guard_first','guard_middle','guard_last','reverse_probe'):
  assert time.monotonic()-start<25;c=copy.deepcopy(cert);s=c['templates'][-1];ts=c['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
  def term(*z):
   if z not in ix:ix[z]=len(ts);ts.append(list(z))
   return ix[z]
  if mode=='forward':s['output']=term('I',eo,en);s['proof'][s['endpoint']]['formula']=s['output']
  elif mode=='drop_input':s['output']=eo
  elif mode=='HYP':s['proof'][0]['rule']='HYP'
  elif mode=='unpaid_SUBST':s['proof'][0]['rule']='SUBST'
  elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
  elif mode=='GEN_forward':next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
  elif mode=='GEN_source26':next(r for r in s['proof']if r['rule']=='GEN')['args'][0]=term('NUM',26)
  elif mode.startswith('guard_'):del s['disequalities'][{'guard_first':0,'guard_middle':len(s['disequalities'])//2,'guard_last':len(s['disequalities'])-1}[mode]]
  else:
   r=next(r for r in s['proof']if r['rule']=='CALL'and r['args'][0]in('neighborhoodProbe100To4096','neighborhoodProbe4096To100'));r['args'][0]='neighborhoodProbe4096To100'if r['args'][0]=='neighborhoodProbe100To4096'else'neighborhoodProbe100To4096'
  try:replay(c)
  except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(mode)
  else:raise AssertionError(('accepted corruption',mode))
 assert time.monotonic()-start<25
 p=OUT/'native-u-ps-gamma6-reverse-certificate.json';assert not p.exists();p.write_bytes(raw)
 report={'status':'U_PS_GAMMA6_REVERSE_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'root_rows':len(sc['proof']),'root_guards':len(sc['disequalities']),'negative_controls':negative,'actual_PS_P0_Gamma6':[12236,12230,nid],'old_P_P0_Gamma6':[7436,7385,oid]}
except(AssertionError,RecursionError)as ex:
 report={'status':'BOUNDED_STOP_NO_GAMMA6_CERTIFICATE','error':str(ex),'error_type':type(ex).__name__}
report.update({'utc':datetime.now(timezone.utc).isoformat(),'seconds':time.monotonic()-start,'terms':len(g['terms']),'nodes':len(g['nodes']),'alignment_steps':dict(g['steps']),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'setup_sha256':PIN})
p=OUT/'native-u-ps-gamma6-reverse-generation.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
