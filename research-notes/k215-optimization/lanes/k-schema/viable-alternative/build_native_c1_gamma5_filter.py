"""Paid C1 Gamma5 member alpha and exact App conversion; bounded native DAG."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import hashlib,json,copy,time
H=Path(__file__).resolve().parent
setup=H/'setup_native_c1_gamma5.py';assert hashlib.sha256(setup.read_bytes()).hexdigest()=='efa571249e3f4be806b92f5c438bfc1918368f67fb71f195bde241d69fef91c7'
e={'__file__':str(setup)};exec(compile(setup.read_text(),str(setup),'exec'),e);g=e['g'];START=time.monotonic()
APP='c578f14bb45918671b36453a7ad3e1dc82dfa1b80375d502dc9376ae0480c541';app=g['load'](H/'native-c1-gamma0-app-certificate.json',APP)
g['base']=copy.deepcopy(app);g['prefix']=copy.deepcopy(app);g['terms']=g['base']['terms'];g['ix']={tuple(t):i for i,t in enumerate(g['terms'])};g['schemas']={s['name']:s for s in app['templates']};g['nodes']=[];g['ni']={};g['START']=START;g['start']=START;g['steps'].clear()
apps={}
for n,z in app['instances'].items():
 a,b=g['parse'](app,z['old']),g['parse'](app,z['actual']);apps[(a,b)]=('c1Gamma0AppRowToCanonical',int(n));apps[(b,a)]=('c1Gamma0CanonicalAppToRow',int(n))
counts={}
@lru_cache(None)
def align(a,b):
 assert time.monotonic()-START<25 and g['fv'](a)==g['fv'](b)
 if a==b:return g['identity'](g['enc'](a))
 if (a,b)in apps:
  name,n=apps[(a,b)];counts[name]=counts.get(name,0)+1;return g['call'](name,g['numeral'](n))
 for oldp,newp,name in[(100,4096,'neighborhoodProbe100To4096'),(4096,100,'neighborhoodProbe4096To100')]:
  pair=g['parse_nb'](a,oldp)
  if pair is not None and b==g['nb'](newp,*pair):
   counts[name]=counts.get(name,0)+1;return g['call'](name,*[g['numeral'](z)for z in pair])
 assert a[0]==b[0],(a[0],b[0])
 if a[0]=='I':return g['implication_map'](g['enc'](a[1]),g['enc'](a[2]),g['enc'](b[1]),g['enc'](b[2]),align(b[1],a[1]),align(a[2],b[2]))
 assert a[0]=='Q';x,c=a[1:];y,d=b[1:]
 if x==y:return g['lift'](g['numeral'](x),align(c,d))
 assert y not in g['fv'](c)-{x};af,_=g['Alpha'](c,x,y);counts['paid_alpha']=counts.get('paid_alpha',0)+1
 return g['compose'](af,g['lift'](g['numeral'](y),align(g['subst'](c,x,y),d)))
A,B=e['mf']['Filter'],e['filterpartial']
try:
 p=align(A,B);a,b=g['enc'](A),g['enc'](B);assert g['nodes'][p][2]==g['I'](a,b)
 sc=g['export']('c1Gamma5FilterToCanonicalAppsOldDomains',(),p,[list(z)for z in sorted(g['required'](p))]);ts=g['terms']
 for x,y in sc['disequalities']:assert ts[x][0]==ts[y][0]=='NUM'and ts[x][1]!=ts[y][1]
 cert={**g['base'],'format':'native-c1-gamma5-filter-v1','terms':ts,'templates':app['templates']+[sc],'roots':[sc['name']],'parent_certificate_sha256':APP,'source_clause_pair':[8949,6532],'definitions':{'Input':a,'Output':b},'meaning':'Exact outer-aligned C1 Gamma5 Filter with members6/7 implies canonical Apps at members35/36 while retaining old D2 domains. Both member alpha changes and four symbolic App calls plus four native neighborhood-probe calls are actual native proofs. No full P0/P/U.'}
 reader=H/'review_native_empty_relation_steps.py';r={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),r);replay=r['ns']['replay'];done,_,_,_=replay(cert)
 neg=[]
 for mode in('HYP','SUBST','MPself','GENfuture','missing_first_guard','missing_last_guard','bad_App_row'):
  assert time.monotonic()-START<25;c=copy.deepcopy(cert);s=c['templates'][-1]
  if mode in('HYP','SUBST'):s['proof'][0]['rule']=mode
  elif mode=='MPself':j,row=next((j,row)for j,row in enumerate(s['proof'])if row['rule']=='MP');row['args'][0]=j
  elif mode=='GENfuture':next(row for row in s['proof']if row['rule']=='GEN')['args'][1]=len(s['proof'])
  elif mode=='bad_App_row':
   row=next(row for row in s['proof']if row['rule']=='CALL'and row['args'][0].startswith('c1Gamma0')); args=list(row['args']); actual=list(args[1]); actual[0]=ts.index(['NUM',5]); args[1]=actual; row['args']=args
  else:del s['disequalities'][0 if mode=='missing_first_guard'else -1]
  try:replay(c)
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append(mode)
  else:raise AssertionError(('accepted',mode))
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-START<25
 dest=H/'native-c1-gamma5-filter-certificate.json';assert not dest.exists();dest.write_bytes(raw)
 report={'status':'C1_GAMMA5_FILTER_NATIVE_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'rows':len(sc['proof']),'guards':len(sc['disequalities']),'terms':len(ts),'nodes':len(g['nodes']),'counts':counts,'negative_controls':neg}
except(AssertionError,RecursionError)as ex:report={'status':'BOUNDED_C1_GAMMA5_FILTER_STOPPED','error':str(ex),'terms':len(g['terms']),'nodes':len(g['nodes'])}
report.update({'utc':datetime.now(timezone.utc).isoformat(),'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'setup_sha256':hashlib.sha256(setup.read_bytes()).hexdigest()});dest=H/'native-c1-gamma5-filter-generation.json';assert not dest.exists();dest.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))

