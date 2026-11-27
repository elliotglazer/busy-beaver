"""Exact C1 Gamma2 linked native proof; every finite parent is replayed."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import hashlib,json,copy,time
H=Path(__file__).resolve().parent;ROOT=H.parents[2];E=ROOT/'lanes/equality-seed/full-q-n-calculus';Q=ROOT/'lanes/q-machine/viable-alternative'
setup=H/'setup_native_c1_gamma2.py';assert hashlib.sha256(setup.read_bytes()).hexdigest()=='dcecd9ec05ec926d74d1c9d2a1d166816e1c98270e9d9d9e0986a0ef3fd08c23'
e={'__file__':str(setup)};exec(compile(setup.read_text(),str(setup),'exec'),e);g=e['g'];START=time.monotonic()
spec={
'outer':(H/'native-c1-gamma2-outer-certificate.json','0bcd6235b4ea2dcf4c9f8e4b467fd7e152bb8cecab059397ffa81b049c12493c'),
'filter':(H/'native-c1-gamma2-filter-certificate.json','e35175fb041bc6688cf7cdecf7d7294ce16759388696d6c3807f3feac0160ed7'),
'well_paramA':(H/'native-c1-gamma0-well_param-certificate.json','6e1a5605040f8910ceea26a2006cfd43ce51a28f0423f50dbd2d8fabccff2eff'),
'well_paramB':(H/'native-c1-gamma2-well_param-certificate.json','5eaadfc9353c025cc7c557a46f2da6c9dbd754f2a4d324f3a6a008d6e19f6215'),
'well_output':(H/'native-c1-gamma2-well_output-certificate.json','3c32b29cd589f8e6063d5f6adf090b004bd45e517279db2e645ec9859aada9a6'),
'domains':(Q/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
certs={k:g['load'](p,pin)for k,(p,pin)in spec.items()};pins={k:pin for k,(_,pin)in spec.items()}
r=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(r.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';rr={'__file__':str(r)};exec(compile(r.read_text().split('SUBPIN=')[0],str(r),'exec'),rr);replay=rr['ns']['replay'];verified={}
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
register('well_paramA','c1Gamma0CanonicalWell31_32ToOld');register('well_paramB','c1Gamma2CanonicalWell33_34ToOld');register('well_output','c1Gamma2OldWell35_36ToCanonical')
for n in range(31,39):
 for name in('domainProbe2ToFresh','domainFreshToProbe2'):register('domains',name,(term('NUM',n),term('NUM',n+1)))
counts={}
@lru_cache(None)
def prove(a,b):
 assert time.monotonic()-START<25
 if a==b:counts['identity']=counts.get('identity',0)+1;return call('ops','gamma0Identity',(a,))
 if(a,b)in leaves:
  counts['leaf']=counts.get('leaf',0)+1;alias,name,args=leaves[(a,b)];return call(alias,name,args)
 if(a,b)==(filter_old,filter_actual):
  counts['filter']=counts.get('filter',0)+1;return compose(call('filter','c1Gamma2FilterToCanonicalAppsOldDomains'),prove(filter_partial,b))
 s,t=terms[a],terms[b];assert s[0]==t[0],('kind',a,b)
 if s[0]=='I':
  p=prove(t[1],s[1]);q=prove(s[2],t[2]);return mp(mp(call('ops','gamma0ImplicationCongruence',(s[1],t[1],s[2],t[2])),p),q)
 assert s[0]=='Q'and s[1]==t[1],('uncovered',a,b,s[:2],t[:2]);p=gen(s[1],prove(s[2],t[2]));return mp(call('ops','distribution',(s[2],t[2],s[1])),p)
p=call('outer','c1Gamma2OldToOuterAligned');q=prove(middle,target);last=compose(p,q);output=term('I',old,target);assert rows[last]['formula']==output
link={'format':'concrete-c1-gamma2-linked-native-dag-v1','parent_pins':pins,'terms':terms,'proof':rows,'endpoint':last,'output':output,'definitions':{'OldAlignedGamma2':old,'OuterRenamedGamma2':middle,'ActualGamma2':target,'OldAlignedFilter':filter_old,'CanonicalAppsOldDomains':filter_partial,'ActualFilter':filter_actual},'aligned_whole_p_sha256':e['AP'],'full_x0_sha256':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','whole_witness_sha256':'4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86','source_terms':{'aligned_P0':9149,'old_gamma2':8831,'actual_P0':7073,'actual_gamma2':6431},'meaning':'Closed exact C1 Gamma2 implication8831->6431. Every finite parent is replayed; linked CALL,MP and closed GEN only. No full P0/P/U or kernel theorem.'}
def check(c):
 assert c['parent_pins']==pins and c['terms']==terms and c['definitions']==link['definitions'] and c['source_terms']==link['source_terms']
 for key in('aligned_whole_p_sha256','full_x0_sha256','whole_witness_sha256'):assert c[key]==link[key]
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
bad('wrong_source_clause',lambda c:c['source_terms'].__setitem__('actual_gamma2',6471))
bad('wrong_final_formula',lambda c:c.__setitem__('output',term('NUM',1)))
bad('wrong_final_dependency',lambda c:c['proof'][-1]['args'].__setitem__(1,0))
raw=(json.dumps(link,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-START<25
out=H/'native-c1-gamma2-linked-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C1_GAMMA2_COMPLETE_LINKED_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'parents':pins,'parent_templates':{k:len(c['templates'])for k,c in certs.items()},'linked_rows':len(rows),'local_terms':len(terms),'closed_GEN_rows':sum(r['rule']=='GEN'for r in rows),'counts':counts,'negative_controls':neg,'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()};out=H/'native-c1-gamma2-linked-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
