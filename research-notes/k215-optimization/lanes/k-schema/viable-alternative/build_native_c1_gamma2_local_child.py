"""One bounded actual C1 Gamma2 alpha or Well child."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,copy,time,sys
H=Path(__file__).resolve().parent;setup=H/'setup_native_c1_gamma2.py';assert hashlib.sha256(setup.read_bytes()).hexdigest()=='dcecd9ec05ec926d74d1c9d2a1d166816e1c98270e9d9d9e0986a0ef3fd08c23';e={'__file__':str(setup)};exec(compile(setup.read_text(),str(setup),'exec'),e)
g=e['g'];kind=sys.argv[1];assert kind in('outer','well_param','well_output');START=time.monotonic();g['START']=START;g['start']=START;g['steps'].clear()
if kind=='outer':A,B=e['old'],e['middle'];name='c1Gamma2OldToOuterAligned'
elif kind=='well_param':A,B=e['newfields']['WellB'],e['mf']['WellB'];name='c1Gamma2CanonicalWell33_34ToOld'
else:A,B=e['mf']['WellT'],e['newfields']['WellT'];name='c1Gamma2OldWell35_36ToCanonical'
try:
 p=g['align_one'](A,B);a,b=g['enc'](A),g['enc'](B);assert g['nodes'][p][2]==g['I'](a,b);sc=g['export'](name,(),p,[list(z)for z in sorted(g['required'](p))])
 ts=g['terms'];assert len(ts)<=50000 and len(g['nodes'])<=50000
 for x,y in sc['disequalities']:assert ts[x][0]==ts[y][0]=='NUM'and ts[x][1]!=ts[y][1]
 cert={**g['base'],'format':'native-c1-gamma2-'+kind+'-v1','terms':ts,'templates':g['prefix']['templates']+[sc],'roots':[name],'parent_certificate_sha256':g['PIN'],'aligned_whole_p_sha256':e['AP'],'source_clause_pair':[8831,6431],'definitions':{'Input':a,'Output':b},'meaning':'One exact C1 Gamma2 '+kind+' child; no free label substitution inference or full P0/P/U claim.'}
 reader=H/'review_native_empty_relation_steps.py';r={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),r);replay=r['ns']['replay'];done,_,_,_=replay(cert)
 neg=[]
 for mode in('HYP','SUBST','MPself','GENfuture','missing_first_guard','missing_last_guard'):
  assert time.monotonic()-START<25;c=copy.deepcopy(cert);s=c['templates'][-1]
  if mode in('HYP','SUBST'):s['proof'][0]['rule']=mode
  elif mode=='MPself':j,row=next((j,row)for j,row in enumerate(s['proof'])if row['rule']=='MP');row['args'][0]=j
  elif mode=='GENfuture':next(row for row in s['proof']if row['rule']=='GEN')['args'][1]=len(s['proof'])
  else:del s['disequalities'][0 if mode=='missing_first_guard'else -1]
  try:replay(c)
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append(mode)
  else:raise AssertionError(('accepted',mode))
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-START<25
 dest=H/('native-c1-gamma2-'+kind+'-certificate.json');assert not dest.exists();dest.write_bytes(raw)
 report={'status':'C1_GAMMA0_LOCAL_CHILD_NATIVE_PASS_PENDING_REVIEW','kind':kind,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'rows':len(sc['proof']),'guards':len(sc['disequalities']),'terms':len(ts),'nodes':len(g['nodes']),'negative_controls':neg}
except(AssertionError,RecursionError)as ex:report={'status':'BOUNDED_C1_GAMMA0_CHILD_STOPPED','kind':kind,'error':str(ex),'terms':len(g['terms']),'nodes':len(g['nodes'])}
report.update({'utc':datetime.now(timezone.utc).isoformat(),'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'setup_sha256':hashlib.sha256(setup.read_bytes()).hexdigest()});dest=H/('native-c1-gamma2-'+kind+'-generation.json');assert not dest.exists();dest.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
