"""Bounded independent C1 Gamma5 source, native-parent and link audit."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import json,hashlib,copy,time,datetime
ROOT=Path(__file__).resolve().parents[2]; H=ROOT/'lanes/k-schema/viable-alternative'; E=ROOT/'lanes/equality-seed/full-q-n-calculus'; Q=ROOT/'lanes/q-machine/viable-alternative'
START=time.monotonic(); pins={}; cap=3*1048576

def read(path,pin):
 data=path.read_bytes();assert len(data)<=cap and hashlib.sha256(data).hexdigest()==pin
 pins[str(path.relative_to(ROOT))]=pin
 return json.loads(data)

def load_native_reader():
 p=H/'review_native_empty_relation_steps.py'; pin='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1'
 assert hashlib.sha256(p.read_bytes()).hexdigest()==pin;pins[str(p.relative_to(ROOT))]=pin
 e={'__file__':str(p)};exec(compile(p.read_text(encoding='utf-8').split('SUBPIN=')[0],str(p),'exec'),e)
 return e['ns']['replay']

# This pool contains only exact reachable endpoint/instantiation DAGs, never trees.
T=[];pool={}
def node(k,*a):
 z=(k,*a)
 if z not in pool:
  assert len(T)<50000;pool[z]=len(T);T.append(z)
 return pool[z]
N=lambda n:node('NUM',n)
F=N(1)
I=lambda a,b:node('I',a,b)
R=lambda a,b:node('R',N(a),N(b))
Qf=lambda x,a:node('Q',N(x),a)
Neg=lambda a:I(a,F)
And=lambda a,b:Neg(I(a,Neg(b)))
Iff=lambda a,b:And(I(a,b),I(b,a))
Ex=lambda x,a:Neg(Qf(x,Neg(a)))

def decode(c,j,binding=None):
 binding=binding or {};ts=c['terms']
 @lru_cache(None)
 def go(i):
  if i in binding:return binding[i]
  z=ts[i]
  if z[0]=='NUM':return N(z[1])
  assert z[0]in ('I','R','Q','E'),('free schema parameter',z)
  return node(z[0],go(z[1]),go(z[2]))
 return go(j)
def num(j):assert T[j][0]=='NUM';return T[j][1]
def arr(a):assert T[a][0]=='I';return T[a][1:]
def both(a):
 m,f=arr(a);assert f==F;a,nb=arr(m);b,f=arr(nb);assert f==F;return a,b
def clauses(a):
 out=[]
 for _ in range(10):a0,a=both(a);out.append(a0)
 return out+[a]
def allD(a,x):assert T[a][0]=='Q' and num(T[a][1])==x;return arr(T[a][2])
def exD(a,x):
 q,f=arr(a);assert f==F and T[q][0]=='Q' and num(T[q][1])==x;b,f=arr(T[q][2]);assert f==F;return both(b)
def fields(a,vs):
 oa,ob,tr,tsu,x,y=vs;da,a=allD(a,oa);db,a=allD(a,ob);dt,a=exD(a,tr);dst,a=exD(a,tsu);wt,fil=both(a);dx,a=allD(fil,x);dy,mat=allD(a,y);fw,bw=both(mat);at,rhs=arr(fw);assert arr(bw)==(rhs,at);rr,negpair=both(rhs);pair,f=arr(negpair);assert f==F;na,nb=both(pair)
 return dict(domains=[da,db,dt,dst,dx,dy],WellT=wt,Filter=fil,Matrix=mat,AppT=at,AppR=rr,NbA=na,NbB=nb)
@lru_cache(None)
def fv(a):
 z=T[a]
 if z[0]=='NUM':assert a==F;return frozenset()
 if z[0]=='R':return frozenset((num(z[1]),num(z[2])))
 if z[0]=='I':return fv(z[1])|fv(z[2])
 assert z[0]=='Q';return fv(z[2])-{num(z[1])}
@lru_cache(None)
def subst(a,x,y):
 z=T[a]
 if z[0]=='NUM':assert a==F;return F
 if z[0]=='R':return R(*(y if num(t)==x else num(t) for t in z[1:]))
 if z[0]=='I':return I(subst(z[1],x,y),subst(z[2],x,y))
 assert z[0]=='Q';b=num(z[1])
 if b==x or x not in fv(z[2]):return a
 assert b!=y,('capture',b,x,y)
 return Qf(b,subst(z[2],x,y))
D=lambda x,p:Qf(p,I(R(1,p),R(x,p)))
Nb=lambda x,y,p:And(Qf(p,Iff(R(x,p),R(y,p))),Qf(p,Iff(R(p,x),R(p,y))))

def main():
 replay=load_native_reader()
 spec={
 'outer':(H/'native-c1-gamma5-outer-certificate.json','d30d57099a605cd95f43812b6da3be0d3dc4a4bd4995c436373336c9a483e700'),
 'filter':(H/'native-c1-gamma5-filter-certificate.json','9a11531f4bd514393321a0489b92655a67ea617df3255c279c4e7245628ab01e'),
 'well_output':(H/'native-c1-gamma0-well_output-certificate.json','9d2190756f894105f5baa874c2d26050c7c8a7f65cecc487290bac35bf8c0bd8'),
 'domains':(Q/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
 'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
 C={k:read(*v) for k,v in spec.items()};verified={};stats={}
 for k,c in C.items():
  assert len(c['terms'])<=50000;done,_,_,counts=replay(c);verified[k]=done;stats[k]=dict(templates=len(done),terms=len(c['terms']),native_rows=sum(len(s['proof'])for s in c['templates']))
  assert time.monotonic()-START<25
 whole=read(H/'native-c1-whole-p-both-outer-certificate.json','39b2264ae1ec5c42bb94046fc34131b0e13379e047595ed27c57508259271ebd')
 done,_,_,_=replay(whole);assert len(whole['terms'])<=50000
 wit=read(H/'native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86')
 src=read(H/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')
 link=read(H/'native-c1-gamma5-linked-certificate.json','307437ce51be50b5fa13557b3355e82a636dc15a6b7a7e166277009de55bee91')
 assert link['parent_pins']=={k:v[1]for k,v in spec.items()}
 old=decode(whole,8949);new=decode(src,6532)
 assert clauses(decode(whole,9149))[5]==old and clauses(decode(src,7073))[5]==new
 assert fv(old)==fv(new)=={1,29}
 original=clauses(decode(wit,7385))[5]
 # Explicitly pay attention to the existing whole-P capture, not raw17->29.
 outerD,rawsecond=allD(original,14); assert T[rawsecond][0]=='Q' and num(T[rawsecond][1])==29
 secondBody=T[rawsecond][2];renamed=Qf(101,subst(secondBody,29,101))
 safeOriginal=Qf(14,I(outerD,renamed))
 assert subst(safeOriginal,17,29)==old
 assert arr(decode(whole,done['c1WholePBothOuterBinders']['output']))==(decode(whole,whole['definitions']['OriginalP7415']),decode(whole,whole['definitions']['OuterAlignedOldP29_30']))
 assert decode(whole,whole['definitions']['OriginalP7415'])==decode(wit,7415)
 # Exact whole-P endpoint contains the paid P0, without replacing its proof.
 @lru_cache(None)
 def contains(a,b):return a==b or (T[a][0]in('I','Q','R','E') and any(contains(t,b)for t in T[a][1:]))
 assert contains(decode(whole,whole['definitions']['OuterAlignedOldP29_30']),decode(whole,9149))
 before=fields(old,(14,101,27,28,6,7));after=fields(new,(31,32,33,34,35,36))
 assert before['NbA']==Nb(6,14,100) and before['NbB']==Nb(7,101,100)
 assert after['NbA']==Nb(35,31,4096) and after['NbB']==Nb(36,32,4096)
 assert before['domains']==[D(z,2)for z in (14,101,27,28,6,7)]
 assert after['domains']==[D(z,z+1)for z in (31,32,33,34,35,36)]
 # Reconstruct outer changes only, with explicit no-capture checks.
 changes=Counter();mapping={14:31,101:32,27:33,28:34}
 @lru_cache(None)
 def move(a):
  z=T[a]
  if z[0]in('NUM','R'):return a
  if z[0]=='I':return I(move(z[1]),move(z[2]))
  x=num(z[1]);b=z[2];y=mapping.get(x,x)
  if x!=y:assert y not in fv(b)-{x};b=subst(b,x,y);changes[x]+=1
  return Qf(y,move(b))
 middle=move(old); assert changes=={14:1,101:1,27:1,28:1}
 mf=fields(middle,(31,32,33,34,6,7));partial=Qf(35,I(D(35,2),Qf(36,I(D(36,2),after['Matrix']))))
 assert [decode(C['outer'],C['outer']['definitions'][x])for x in ('Input','Output')]==[old,middle]
 assert [decode(C['filter'],C['filter']['definitions'][x])for x in ('Input','Output')]==[mf['Filter'],partial]
 assert [decode(link,link['definitions'][x])for x in ('OldAlignedGamma5','OuterRenamedGamma5','ActualGamma5','OldAlignedFilter','CanonicalAppsOldDomains','ActualFilter')]==[old,middle,new,mf['Filter'],partial,after['Filter']]
 app=read(H/'native-c1-gamma0-app-certificate.json','c578f14bb45918671b36453a7ad3e1dc82dfa1b80375d502dc9376ae0480c541')
 assert C['filter']['templates'][:-1]==app['templates'] and C['filter']['terms'][:len(app['terms'])]==app['terms']
 filtercalls=Counter();details=[]
 for row in C['filter']['templates'][-1]['proof']:
  if row['rule']=='CALL' and (row['args'][0].startswith('c1Gamma0')or row['args'][0].startswith('neighborhoodProbe')):
   name,args,_=row['args'];actual=[num(decode(C['filter'],a))for a in args];filtercalls[name]+=1;details.append([name,actual])
 assert filtercalls=={'c1Gamma0CanonicalAppToRow':2,'c1Gamma0AppRowToCanonical':2,'neighborhoodProbe4096To100':2,'neighborhoodProbe100To4096':2}
 assert {tuple(x[1])for x in details if x[0].startswith('c1Gamma0')}=={(29,),(33,)}
 assert {tuple(x[1])for x in details if x[0].startswith('neighborhood')}=={(35,31),(36,32)}
 for k,c in C.items():
  for name in c['roots']:
   sc=verified[k][name]
   if not sc['parameters']:
    assert not sc['guards'];assert all(c['terms'][a][0]==c['terms'][b][0]=='NUM' and c['terms'][a][1]!=c['terms'][b][1] for a,b in sc.get('disequalities',[]))
 def check_link(c):
  assert c['parent_pins']=={k:v[1]for k,v in spec.items()}
  assert c['source_terms']==dict(aligned_P0=9149,old_gamma5=8949,actual_P0=7073,actual_gamma5=6532)
  assert c['aligned_whole_p_sha256']=='39b2264ae1ec5c42bb94046fc34131b0e13379e047595ed27c57508259271ebd'
  assert c['full_x0_sha256']=='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
  assert c['whole_witness_sha256']=='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'
  forms=[]
  for j,row in enumerate(c['proof']):
   rule=row['rule']
   if rule=='CALL':
    alias=row['parent'];s=verified[alias][row['export']];args=[decode(c,a)for a in row['args']]
    assert len(args)==len(s['parameters'])and not s['guards'];binding=dict(zip(s['parameters'],args))
    for a,b in s.get('disequalities',[]):assert num(decode(C[alias],a,binding))!=num(decode(C[alias],b,binding))
    result=decode(C[alias],s['output'],binding)
   elif rule=='MP':
    p,q=row['args'];assert 0<=p<j and 0<=q<j;a,b=arr(forms[p]);assert a==forms[q];result=b
   else:
    assert rule=='GEN';x,p=row['args'];assert 0<=p<j;result=Qf(num(decode(c,x)),forms[p])
   assert result==decode(c,row['formula']);forms.append(result)
  assert c['endpoint']==len(forms)-1 and forms[-1]==decode(c,c['output'])==I(old,new)
  return len(forms)
 assert check_link(link)==86
 negative=[]
 def reject(name,checker,data,mut):
  b=copy.deepcopy(data);mut(b)
  try:checker(b)
  except (AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
  else:raise AssertionError(('negative accepted',name))
 for alias in ('outer','filter'):
  c=C[alias]
  reject(alias+'_HYP',replay,c,lambda z:z['templates'][-1]['proof'][0].__setitem__('rule','HYP'))
  reject(alias+'_SUBST',replay,c,lambda z:z['templates'][-1]['proof'][0].__setitem__('rule','SUBST'))
  reject(alias+'_missing_guard',replay,c,lambda z:z['templates'][-1]['disequalities'].pop())
 def wrong_app(z):
  r=next(r for r in z['templates'][-1]['proof']if r['rule']=='CALL'and r['args'][0].startswith('c1Gamma0'));r['args'][1][0]=z['terms'].index(['NUM',5])
 reject('filter_forbidden_App5',replay,C['filter'],wrong_app)
 reject('link_bad_pin',check_link,link,lambda z:z['parent_pins'].__setitem__('filter','0'*64))
 reject('link_invented_rule',check_link,link,lambda z:z['proof'][0].__setitem__('rule','AXIOM'))
 reject('link_wrong_source',check_link,link,lambda z:z['source_terms'].__setitem__('old_gamma5',8948))
 reject('link_wrong_final_formula',check_link,link,lambda z:z.__setitem__('output',0))
 mi=next(i for i,r in enumerate(link['proof'])if r['rule']=='MP');gi=next(i for i,r in enumerate(link['proof'])if r['rule']=='GEN');di=next(i for i,r in enumerate(link['proof'])if r.get('parent')=='domains')
 reject('link_MP_self',check_link,link,lambda z:z['proof'][mi]['args'].__setitem__(0,mi))
 reject('link_GEN_future',check_link,link,lambda z:z['proof'][gi]['args'].__setitem__(1,len(z['proof'])))
 reject('link_domain_collision',check_link,link,lambda z:z['proof'][di]['args'].__setitem__(1,z['proof'][di]['args'][0]))
 elapsed=time.monotonic()-START;assert elapsed<25 and len(T)<=50000
 report=dict(status='INDEPENDENT_C1_GAMMA5_SOURCE_AND_NATIVE_PASS',utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),exact_endpoint=[8949,6532],source_free_labels=[1,29],capture={'old_bound_object':29,'after_whole_P_capture':101,'later_outer_roles':[[14,31],[101,32],[27,33],[28,34]]},parents=stats,whole_P_replayed_templates=len(done),link_rows=86,link_GEN=sum(r['rule']=='GEN'for r in link['proof']),filter_calls=details,independent_negative_controls=negative,endpoint_dag_terms=len(T),seconds=elapsed,pins=pins,checker_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),scope='One closed C1 Gamma5 clause implication only; whole-P parent replayed and capture checked. No full P/U/X0 or Lean theorem.')
 dest=Path(__file__).with_name('c1-gamma5-independent-check.json');data=(json.dumps(report,indent=2)+'\n').encode();assert len(data)<cap;dest.write_bytes(data);print(json.dumps({'status':report['status'],'seconds':elapsed,'negative_controls':len(negative),'sha256':hashlib.sha256(data).hexdigest()}))
if __name__=='__main__':main()
