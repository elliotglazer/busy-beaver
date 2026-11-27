"""Exact output-PT Gamma10 linked native proof; every finite parent is replayed."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import hashlib,json,copy,time
H=Path(__file__).resolve().parent;ROOT=H.parents[2];E=ROOT/'lanes/equality-seed/full-q-n-calculus';Q=ROOT/'lanes/q-machine/viable-alternative';M=ROOT/'lanes/logical-basis/bb195-metatheory';K=ROOT/'lanes/k-schema/viable-alternative'
setup=H/'setup-native-u-output-pt-gamma10.py';assert hashlib.sha256(setup.read_bytes()).hexdigest()=='462ae59e42379d8efed0db8610492e186f8d96c6b17a48d2d9f30b28af86bedf'
e={'__file__':str(setup)};exec(compile(setup.read_text(),str(setup),'exec'),e);g=e['g'];START=time.monotonic()
spec={
'outer':(H/'native-u-output-pt-gamma10-outer-certificate.json','b00cb8ed0bbc86c8050460e3e80f1f6b5e6d28e77da3d20b86b4ca92c5f00966'),
'filter':(H/'native-u-output-pt-gamma10-filter-certificate.json','3f39f99f6793c07406ea2ad8742125ba15a1f475507ed60891d513be33d9c1ba'),
'well_paramA':(M/'native-u-ps-gamma6-well-certificate.json','5c4bbd2a8e7c55b26c1b4c21d6785bb4198c18f90d98c1014395bc94e76e586b'),
'well_paramB':(M/'native-u-ps-gamma8-well-certificate.json','15f9220440bb25a63bab2848a8e8759202ece59d9c9248b55f3e447ab8ab2788'),
'well_output':(Q/'native-u-output-pt-gamma2-well-certificate.json','de0947cb5ab81d4a80014bcbaebaccaab4ac4e3d6be2a558d7b65689c7d2eb73'),
'domains':(Q/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
'apps':(Q/'native-u-output-pt-gamma2-app-certificate.json','93b738d3d5cc04769ef52204ba2ebe2cf43068989dc55e5eecba688620b5916e'),
'edge':(K/'native-u-output-pt-gamma9-inner-edge-app-certificate.json','a235949db1991e504c5082389b674a4fa638c51b28f24f0b94e7963a6a82eb58'),
'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
certs={k:g['load'](p,pin)for k,(p,pin)in spec.items()};pins={k:pin for k,(_,pin)in spec.items()}
r=K/'review_native_empty_relation_steps.py';assert hashlib.sha256(r.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';rr={'__file__':str(r)};exec(compile(r.read_text().split('SUBPIN=')[0],str(r),'exec'),rr);replay=rr['ns']['replay'];verified={}
for k,c in certs.items():
 assert time.monotonic()-START<25 and len(spec[k][0].read_bytes())<3*1048576
 done,_,_,_=replay(c);verified[k]={s['name']:s for s in c['templates']};assert len(done)==len(c['templates'])
terms=[];ix={};rows=[]
def term(k,*a):
 z=(k,*a)
 if z not in ix:assert len(terms)<50000;ix[z]=len(terms);terms.append(list(z))
 return ix[z]
def ci(c,j,binding=None):
 binding=binding or {};memo={}
 def go(i):
  if i in binding:return binding[i]
  if i in memo:return memo[i]
  t=c['terms'][i]
  if t[0]in('I','Q','R','E'):v=term(t[0],go(t[1]),go(t[2]))
  else:assert t[0]=='NUM',('unbound',t);v=term(*t)
  memo[i]=v;return v
 return go(j)
@lru_cache(None)
def enc(a):
 if a[0]=='F':return term('NUM',1)
 if a[0]=='R':return term('R',term('NUM',a[1]),term('NUM',a[2]))
 if a[0]=='I':return term('I',enc(a[1]),enc(a[2]))
 assert a[0]=='Q';return term('Q',term('NUM',a[1]),enc(a[2]))
def call_formula(alias,name,args):
 s=verified[alias][name];assert len(args)==len(s['parameters'])and not s['guards'];binding=dict(zip(s['parameters'],args))
 for a,b in s['disequalities']:
  u,v=terms[ci(certs[alias],a,binding)],terms[ci(certs[alias],b,binding)];assert u[0]==v[0]=='NUM'and u[1]!=v[1]
 return ci(certs[alias],s['output'],binding)
def call(alias,name,args=()):
 f=call_formula(alias,name,list(args));rows.append({'rule':'CALL','parent':alias,'export':name,'args':list(args),'formula':f});return len(rows)-1
def mp(p,q):
 a=terms[rows[p]['formula']];assert a[0]=='I'and a[1]==rows[q]['formula'];rows.append({'rule':'MP','args':[p,q],'formula':a[2]});return len(rows)-1
def gen(x,p):
 assert terms[x][0]=='NUM';rows.append({'rule':'GEN','args':[x,p],'formula':term('Q',x,rows[p]['formula'])});return len(rows)-1
def compose(p,q):
 a,b=terms[rows[p]['formula']],terms[rows[q]['formula']];assert a[0]==b[0]=='I'and a[2]==b[1];return mp(mp(call('ops','composition',(a[1],a[2],b[2])),p),q)
old,middle,target=map(enc,(e['old'],e['middle'],e['new']));filter_old,filter_partial,filter_actual=map(enc,(e['mf']['Filter'],e['filterpartial'],e['newfields']['Filter']))
assert ci(certs['outer'],certs['outer']['definitions']['Input'])==old and ci(certs['outer'],certs['outer']['definitions']['Output'])==middle
assert ci(certs['filter'],certs['filter']['definitions']['Input'])==filter_old and ci(certs['filter'],certs['filter']['definitions']['Output'])==filter_partial
leaves={}
def register(alias,name,args=()):
 f=call_formula(alias,name,list(args));z=terms[f];assert z[0]=='I';leaves[(z[1],z[2])]=(alias,name,args)
register('well_paramA','actual10861ToOldWell30Support31');register('well_paramB','actual11618ToOldWell32Support33');register('well_output','oldWell34Support35ToActual12546')
for n in range(30,39):
 for name in('domainProbe2ToFresh','domainFreshToProbe2'):register('domains',name,(term('NUM',n),term('NUM',n+1)))
for n,key in[(28,'AppR'),(34,'AppT')]:
 for name in('outputPTGamma2AppOldToActual','outputPTGamma2AppActualToOld'):register('apps',name,(term('NUM',n),))
 assert call_formula('apps','outputPTGamma2AppOldToActual',[term('NUM',n)])==term('I',enc(e['mmf'][key]),enc(e['newfields'][key]))
for n,key in[(30,'EdgeA'),(32,'EdgeB')]:
 for name in('uOutputPtGamma9InnerEdgeRowToCanonical','uOutputPtGamma9InnerEdgeCanonicalToRow'):register('edge',name,(term('NUM',n),))
 assert call_formula('edge','uOutputPtGamma9InnerEdgeRowToCanonical',[term('NUM',n)])==term('I',enc(e['mmf'][key]),enc(e['newfields'][key]))
 assert call_formula('edge','uOutputPtGamma9InnerEdgeCanonicalToRow',[term('NUM',n)])==term('I',enc(e['newfields'][key]),enc(e['mmf'][key]))
for name in('neighborhoodProbe100To4096','neighborhoodProbe4096To100'):register('ops',name,(term('NUM',36),term('NUM',37)))
counts={}
@lru_cache(None)
def prove(a,b):
 assert time.monotonic()-START<25
 if a==b:counts['identity']=counts.get('identity',0)+1;return call('ops','gamma0Identity',(a,))
 if(a,b)in leaves:
  counts['leaf']=counts.get('leaf',0)+1;alias,name,args=leaves[(a,b)];return call(alias,name,args)
 if(a,b)==(filter_old,filter_actual):
  counts['filter']=counts.get('filter',0)+1;return compose(call('filter','uOutputPtGamma10FilterToMembersAligned'),prove(filter_partial,b))
 s,t=terms[a],terms[b];assert s[0]==t[0],('kind',a,b)
 if s[0]=='I':
  p=prove(t[1],s[1]);q=prove(s[2],t[2]);return mp(mp(call('ops','gamma0ImplicationCongruence',(s[1],t[1],s[2],t[2])),p),q)
 assert s[0]=='Q'and s[1]==t[1],('uncovered',a,b,s[:2],t[:2]);p=gen(s[1],prove(s[2],t[2]));return mp(call('ops','distribution',(s[2],t[2],s[1])),p)
p=call('outer','uOutputPtGamma10OldToOuterAligned');q=prove(middle,target);last=compose(p,q);output=term('I',old,target);assert rows[last]['formula']==output
link={'format':'concrete-u-output-pt-gamma10-linked-native-dag-v1','parent_pins':pins,'terms':terms,'proof':rows,'endpoint':last,'output':output,'definitions':{'OldAlignedGamma10':old,'OuterRenamedGamma10':middle,'ActualGamma10':target,'OldAlignedFilter':filter_old,'CanonicalAppsOldDomains':filter_partial,'ActualFilter':filter_actual},'paid_outer_U_sha256':e['AP'],'intake_sha256':e['IP'],'full_x0_sha256':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','whole_witness_sha256':e['OP'],'source_terms':{'intake_common_P0':3196,'intake_old_gamma10':2399,'raw_old_gamma10':7355,'actual_P0':13158,'actual_gamma10':13128},'meaning':'Closed exact output-PT Gamma10 implicationS(raw7355,17,28)->13128. Every finite parent is replayed; linked CALL,MP and closed GEN only. No full P0/P/U or kernel theorem.'}
def check(c):
 assert c['parent_pins']==pins and c['terms']==terms and c['definitions']==link['definitions'] and c['source_terms']==link['source_terms']
 for key in('paid_outer_U_sha256','intake_sha256','full_x0_sha256','whole_witness_sha256'):assert c[key]==link[key]
 ds=[]
 for j,row in enumerate(c['proof']):
  rule=row['rule']
  if rule=='CALL':f=call_formula(row['parent'],row['export'],row['args'])
  elif rule=='MP':
   p,q=row['args'];assert 0<=p<j and 0<=q<j;z=terms[ds[p]];assert z[0]=='I'and z[1]==ds[q];f=z[2]
  else:
   assert rule=='GEN';x,p=row['args'];assert terms[x][0]=='NUM'and 0<=p<j;f=term('Q',x,ds[p])
  assert f==row['formula'];ds.append(f)
 assert c['endpoint']==len(ds)-1 and ds[c['endpoint']]==c['output']==output
check(link);neg=[]
def bad(name,fn):
 c=copy.deepcopy(link);fn(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append(name)
 else:raise AssertionError(('accepted',name))
bad('bad_parent_pin',lambda c:c['parent_pins'].__setitem__('filter','0'*64))
bad('invented_rule',lambda c:c['proof'][0].__setitem__('rule','AXIOM'))
bad('invented_export',lambda c:c['proof'][0].__setitem__('export','invented'))
mi=next(j for j,r in enumerate(rows)if r['rule']=='MP');gi=next(j for j,r in enumerate(rows)if r['rule']=='GEN');di=next(j for j,r in enumerate(rows)if r.get('parent')=='domains')
bad('mp_self',lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
bad('gen_future',lambda c:c['proof'][gi]['args'].__setitem__(1,len(rows)))
bad('wrong_gen_binder',lambda c:c['proof'][gi]['args'].__setitem__(0,term('NUM',99)))
bad('domain_guard_collision',lambda c:c['proof'][di]['args'].__setitem__(1,c['proof'][di]['args'][0]))
bad('wrong_source_clause',lambda c:c['source_terms'].__setitem__('actual_gamma10',12966))
bad('wrong_final_formula',lambda c:c.__setitem__('output',term('NUM',1)))
bad('wrong_final_dependency',lambda c:c['proof'][-1]['args'].__setitem__(1,0))
ei=next(j for j,r in enumerate(rows)if r.get('parent')=='edge');ai=next(j for j,r in enumerate(rows)if r.get('parent')=='apps')
bad('wrong_edge_row',lambda c:c['proof'][ei]['args'].__setitem__(0,term('NUM',34)))
bad('wrong_edge_polarity',lambda c:c['proof'][ei].__setitem__('export','uOutputPtGamma9InnerEdgeCanonicalToRow'if c['proof'][ei]['export']=='uOutputPtGamma9InnerEdgeRowToCanonical'else'uOutputPtGamma9InnerEdgeRowToCanonical'))
bad('wrong_normal_app_row',lambda c:c['proof'][ai]['args'].__setitem__(0,term('NUM',30)))
bad('forbidden_app_row38',lambda c:c['proof'][ai]['args'].__setitem__(0,term('NUM',38)))
for row in(0,1,30,32,36,38,100,4096):
 for name in('uOutputPtGamma9InnerEdgeRowToCanonical','uOutputPtGamma9InnerEdgeCanonicalToRow'):call_formula('edge',name,[term('NUM',row)])
for row in(5,39):
 for name in('uOutputPtGamma9InnerEdgeRowToCanonical','uOutputPtGamma9InnerEdgeCanonicalToRow'):
  try:call_formula('edge',name,[term('NUM',row)])
  except AssertionError:neg.append('forbidden inneredge row '+str(row)+' '+name)
  else:raise AssertionError('false guard accepted')
raw=(json.dumps(link,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-START<25
out=H/'native-u-output-pt-gamma10-linked-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'U_OUTPUT_PT_GAMMA10_COMPLETE_LINKED_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'parents':pins,'parent_templates':{k:len(c['templates'])for k,c in certs.items()},'linked_rows':len(rows),'local_terms':len(terms),'closed_GEN_rows':sum(r['rule']=='GEN'for r in rows),'counts':counts,'negative_controls':neg,'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()};out=H/'native-u-output-pt-gamma10-linked-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))

