"""Bounded exact native App/Well reconstruction for deep reverse Gamma9."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,sys
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative'
setup=H/'setup_native_u_ps_gamma9.py';SETUP='285f9b5c83cf6e7b0ae5fbfe772f65043c65efe8a0ef127df05782dfa4ec8a03';assert hashlib.sha256(setup.read_bytes()).hexdigest()==SETUP
ctx={'__file__':str(setup)};exec(compile(setup.read_text(encoding='utf-8-sig'),str(setup),'exec'),ctx)
kind=sys.argv[1];assert kind=='edge';start=time.monotonic()
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
BP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';base=load(K/'native-neighborhood-probe-change-certificate.json',BP)
if kind=='well':
 sourcepin='5c4bbd2a8e7c55b26c1b4c21d6785bb4198c18f90d98c1014395bc94e76e586b';src=load(H/'native-u-ps-gamma6-well-certificate.json',sourcepin)
 oldnames=['actual10861ToOldWell30Support31'];names=['actual11618ToOldWell32Support33'];perm={n:n+2 for n in range(30,49)}|{49:30,50:31};assert set(perm)==set(perm.values())
else:
 sourcepin='6a324cff301d9f8e5b3b0fcfba56d18e441a19b0521fe3ed9bed68c601d7c1ba';src=load(E/'native-c2-gamma0-shared-app-certificate.json',sourcepin)
 oldnames=['gamma0AppRowToCanonical','gamma0CanonicalAppToRow'];names=['uPSGamma9'+kind.title()+'OldToActual','uPSGamma9'+kind.title()+'ActualToOld']
 a,b,k=(34,35,36)if kind=='app'else((36,36,37)if kind=='diagonal'else(34,36,37))
 perm={30:a,31:b,32:k,33:k+1,34:k+2,35:k+3,36:k+4}
assert src['templates'][:97]==base['templates'];terms=copy.deepcopy(base['terms']);ix={tuple(t):j for j,t in enumerate(terms)}
def term(k,*args):
 z=(k,*args)
 if z not in ix:assert len(terms)<50000;ix[z]=len(terms);terms.append(list(z))
 return ix[z]
@lru_cache(None)
def trans(j):
 z=src['terms'][j]
 if z[0]=='NUM':return term('NUM',perm.get(z[1],z[1]))
 if z[0]=='VAR':return term('VAR','uPSGamma9'+kind,z[2])
 return term(z[0],trans(z[1]),trans(z[2]))
added=[]
for on,nn in zip(oldnames,names):
 s=copy.deepcopy(next(s for s in src['templates']if s['name']==on));s['name']=nn;s['parameters']=[trans(j)for j in s['parameters']];s['output']=trans(s['output'])
 for key in('guards','disequalities'):s[key]=[[trans(a),trans(b)]for a,b in s[key]]
 for r in s['proof']:
  r['formula']=trans(r['formula']);args=r['args'];rule=r['rule']
  if rule=='CALL':r['args']=[args[0],[trans(j)for j in args[1]],args[2]]
  elif rule=='MP':pass
  elif rule=='GEN':r['args']=[trans(args[0]),args[1]]
  elif rule=='R8':r['args']=[*[trans(j)for j in args[:4]],args[4]]
  else:r['args']=[trans(j)for j in args]
 added.append(s)
@lru_cache(None)
def enc(a):
 if a[0]=='F':return term('NUM',1)
 if a[0]=='R':return term('R',term('NUM',a[1]),term('NUM',a[2]))
 if a[0]=='I':return term('I',enc(a[1]),enc(a[2]))
 assert a[0]=='Q';return term('Q',term('NUM',a[1]),enc(a[2]))
instances={};definitions={}
if kind=='well':
 old,actual=enc(ctx['pmm']['WellT']),enc(ctx['pb']['WellT']);assert added[0]['output']==term('I',actual,old)
 definitions={'OldWell32Support33':old,'ActualWell11618':actual}
else:
 row=added[0]['parameters'][0];expected_guard=36 if kind=='app'else 37
 for sc in added:
  gs=[]
  for x,y in sc['disequalities']:
   if row in(x,y):z=y if x==row else x;assert terms[z][0]=='NUM';gs.append(terms[z][1])
   else:assert terms[x][0]==terms[y][0]=='NUM'and terms[x][1]!=terms[y][1]
  assert sorted(gs)==[5,expected_guard]
 @lru_cache(None)
 def inst(j,n):
  if j==row:return term('NUM',n)
  z=terms[j]
  if z[0]in('NUM','VAR'):return j
  return term(z[0],inst(z[1],n),inst(z[2],n))
 selected=[(26,'AppR'),(32,'AppT')]if kind=='app'else([(28,'DiagA')]if kind=='diagonal'else[(30,'EdgeB')])
 for n,key in selected:
  a,b=enc(ctx['pmm'][key]),enc(ctx['pb'][key]);assert inst(added[0]['output'],n)==term('I',a,b)and inst(added[1]['output'],n)==term('I',b,a)
  instances[str(n)]={'old':a,'actual':b,'old_clause_term':ctx['oldparts'][key],'actual_clause_term':ctx['newparts'][key]}
 definitions={'row_parameter':row,'members':([34,35]if kind=='app'else[36,36]if kind=='diagonal'else[34,36])}
cert={**copy.deepcopy(base),'format':'native-u-ps-gamma9-'+kind+'-reconstruction-v1','terms':terms,'templates':base['templates']+added,'roots':names,'parent_certificate_sha256':BP,'source_certificate_sha256':sourcepin,'reconstruction_map':perm,'source_Gamma9_terms':[7244,12144],'actual_PS_P0':[12236,12230],'definitions':definitions,'instances':instances,'meaning':'New exact '+kind+' native proof rows reconstructed and fully replayed, not an arbitrary variable-substitution rule. Only the specified deep U-input Gamma9 local interfaces; no full Gamma9/P/U claim.'}
rp=H.parents[2]/'lanes/logical-basis/bb195-metatheory/check-native-library-q218.py';assert hashlib.sha256(rp.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];done,_,_,counts=replay(cert);assert not counts.get('CODE_ALIAS_R00',0)
negative=[]
for mode in('reverse','false','HYP','SUBST','selfMP','GEN_forward','guard_first','guard_last'):
 c=copy.deepcopy(cert);s=c['templates'][-1]
 if mode=='reverse':z=terms[s['output']];s['output']=term('I',z[2],z[1]);c['terms']=copy.deepcopy(terms);s['proof'][s['endpoint']]['formula']=s['output']
 elif mode=='false':s['output']=term('NUM',1)
 elif mode in('HYP','SUBST'):s['proof'][0]['rule']=mode
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GEN_forward':next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
 else:del s['disequalities'][0 if mode=='guard_first'else -1]
 try:replay(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(mode)
 else:raise AssertionError(('accepted corruption',mode))
if kind!='well':
 for idx in(97,98):
  for forbidden in(5,expected_guard):
   c=copy.deepcopy(cert);s=c['templates'][idx];j=next(j for j,p in enumerate(s['disequalities'])if row in p and any(c['terms'][z]==['NUM',forbidden]for z in p));del s['disequalities'][j]
   try:replay(c)
   except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(str(idx)+'_missing_symbolic_guard'+str(forbidden))
   else:raise AssertionError('accepted missing symbolic guard')
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-start<25
p=H/('native-u-ps-gamma9-'+kind+'-certificate.json');assert not p.exists();p.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'DEEP_GAMMA9_RECONSTRUCTED_NATIVE_CHILD_PASS_PENDING_REVIEW','kind':kind,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'terms':len(terms),'rows':[len(s['proof'])for s in added],'guards':[len(s['disequalities'])for s in added],'negative_controls':negative,'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'setup_sha256':SETUP,'source_certificate_sha256':sourcepin}
p=H/('native-u-ps-gamma9-'+kind+'-generation.json');assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))

