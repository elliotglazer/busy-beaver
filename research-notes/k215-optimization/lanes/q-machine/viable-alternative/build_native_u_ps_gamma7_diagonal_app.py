"""Exact diagonal App leaf for deeper U-input Gamma7, with paid native proof."""
from pathlib import Path
from datetime import datetime,timezone
import ast,copy,json,hashlib,time,sys,os
OUT=Path(__file__).resolve().parent;seed=OUT/'setup_native_u_ps_gamma7.py';SPIN='c529434a592612ed106cb258c50f9893c34ba2af329a12a5ff21013a03fba0d9';assert hashlib.sha256(seed.read_bytes()).hexdigest()==SPIN
OWNER_OUTPUT=Path('C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/q-machine/viable-alternative').resolve()
assert OUT == OWNER_OUTPUT
# Enforce the assigned write boundary even across the read-only helper imports.
def own_lane_writes(event,args):
 if event == 'open':
  path,mode,flags=args
  if (isinstance(mode,str) and any(c in mode for c in 'wax+')) or (isinstance(flags,int) and flags & (os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC|os.O_APPEND)):
   assert isinstance(path,(str,bytes,os.PathLike)) and Path(path).resolve().parent == OWNER_OUTPUT, ('write outside assigned lane',path)
sys.addaudithook(own_lane_writes)
ctx={'__file__':str(seed)};exec(compile(seed.read_text().split('\ntry:\n')[0],str(seed),'exec'),ctx);g=ctx['g'];start=time.monotonic();g['start']=start;g['START']=start;g['steps'].clear()
old=g['subst'](g['subst'](ctx['pa']['Diagonal'],12,28),7,33);new=ctx['pb']['Diagonal'];assert g['fv'](old)==g['fv'](new)=={1,28,33}
def rawdiag(c,j):
 ts=c['terms'];F=next(i for i,t in enumerate(ts)if t==['NUM',1])
 def imp(k):assert ts[k][0]=='I';return ts[k][1:]
 def both(k):p,f=imp(k);assert f==F;a,n=imp(p);b,f=imp(n);assert f==F;return a,b
 def ex(k):q,f=imp(k);assert f==F and ts[q][0]=='Q';b,f=imp(ts[q][2]);assert f==F;return both(b)
 for _ in range(2):assert ts[j][0]=='Q';_,j=imp(ts[j][2])
 _,j=imp(j);_,j=ex(j);_,j=ex(j);_,j=both(j)
 for _ in range(2):assert ts[j][0]=='Q';_,j=imp(ts[j][2])
 fw,_=both(j);_,meet=imp(fw);_,diag=both(meet);return diag
od=rawdiag(ctx['O'],7015);nd=rawdiag(ctx['S'],11934)
assert g['parse'](ctx['O'],od)==ctx['pa']['Diagonal'] and g['parse'](ctx['S'],nd)==new
try:
 f=g['align_one'](old,new);r=g['align_one'](new,old);terms,nodes=g['terms'],g['nodes'];a,b=g['enc'](old),g['enc'](new)
 assert nodes[f][2]==g['I'](a,b) and nodes[r][2]==g['I'](b,a)
 names=['uPSGamma7DiagonalAppOldToActual','uPSGamma7DiagonalAppActualToOld']
 roots=[g['export'](name,(),p,[list(x)for x in sorted(g['required'](p))])for name,p in zip(names,(f,r))]
 for sc in roots:
  for x,y in sc['disequalities']:assert terms[x][0]==terms[y][0]=='NUM'and terms[x][1]!=terms[y][1]
 cert={**g['base'],'format':'native-u-ps-gamma7-diagonal-app-v1','templates':g['prefix']['templates']+roots,'roots':names,'parent_certificate_sha256':g['INPUTS']['parent'][1],'source_witness_sha256':g['INPUTS']['old'][1],'full_x0_sha256':g['INPUTS']['source'][1],'source_gamma7_terms':[7015,11934],'source_diagonal_App_terms':[od,nd],'formula_only_old_role_alignment':[[12,28],[7,33]],'definitions':{'OldDiagonalApp28_33_33':a,'ActualDiagonalApp28_33_33':b},'meaning':'Two paid native directions for the exact diagonal parameter App(28,33,33) used inside reverse U-input Gamma7. Local old-role alignment defines endpoints only; no full Gamma7 or outer binder proof is claimed.'}
 rp=OUT.parents[2]/'lanes/logical-basis/bb195-metatheory/check-native-library-q218.py';assert hashlib.sha256(rp.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
 for st in ast.parse(rp.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  body.append(st)
 env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];done,_,_,counts=replay(cert);assert len(done)==99 and not counts.get('CODE_ALIAS_R00',0)
 negative=[]
 for index in (97,98):
  for mode in ('reverse_endpoint','drop_antecedent','HYP','unpaid_SUBST','selfMP','GEN_forward','GEN_graph28','guard_first','guard_last','reverse_probe'):
   assert time.monotonic()-start<25;c=copy.deepcopy(cert);s=c['templates'][index];ts=c['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
   def term(*z):
    if z not in ix:ix[z]=len(ts);ts.append(list(z))
    return ix[z]
   if mode=='reverse_endpoint':s['output']=c['templates'][195-index]['output'];s['proof'][s['endpoint']]['formula']=s['output']
   elif mode=='drop_antecedent':s['output']=b if index==97 else a
   elif mode=='HYP':s['proof'][0]['rule']='HYP'
   elif mode=='unpaid_SUBST':s['proof'][0]['rule']='SUBST'
   elif mode=='selfMP':j,z=next((j,z)for j,z in enumerate(s['proof'])if z['rule']=='MP');z['args'][0]=j
   elif mode=='GEN_forward':next(z for z in s['proof']if z['rule']=='GEN')['args'][1]=len(s['proof'])
   elif mode=='GEN_graph28':next(z for z in s['proof']if z['rule']=='GEN')['args'][0]=term('NUM',28)
   elif mode.startswith('guard_'):del s['disequalities'][0 if mode=='guard_first'else -1]
   else:
    z=next(z for z in s['proof']if z['rule']=='CALL'and z['args'][0]in('neighborhoodProbe100To4096','neighborhoodProbe4096To100'));z['args'][0]='neighborhoodProbe4096To100'if z['args'][0]=='neighborhoodProbe100To4096'else'neighborhoodProbe100To4096'
   try:replay(c)
   except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(str(index)+'_'+mode)
   else:raise AssertionError(('accepted corruption',index,mode))
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-start<25
 p=OWNER_OUTPUT/'native-u-ps-gamma7-diagonal-app-certificate.json';assert not p.exists();p.write_bytes(raw)
 report={'status':'U_PS_GAMMA7_DIAGONAL_APP_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'roots':{s['name']:{'rows':len(s['proof']),'guards':len(s['disequalities'])}for s in roots},'source_diagonal_App_terms':[od,nd],'negative_controls':negative}
except(AssertionError,RecursionError)as e:report={'status':'BOUNDED_STOP_NO_DIAGONAL_CERTIFICATE','error':str(e)}
report.update({'utc':datetime.now(timezone.utc).isoformat(),'seconds':time.monotonic()-start,'terms':len(g['terms']),'nodes':len(g['nodes']),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'setup_sha256':SPIN})
p=OWNER_OUTPUT/'native-u-ps-gamma7-diagonal-app-generation.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
