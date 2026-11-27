"""Bounded source-only C3 output reuse and alpha-debt inventory. No native replay."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import hashlib,json,time
OWN=Path(__file__).resolve().parent;W=OWN.parents[2];K=W/'lanes/k-schema/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus';START=time.monotonic()
p=OWN/'review_c3_whole_coordinate_v2.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='b5a20201def70f64d917959187bb4dd534958a48237964c30b67204178b354ef';s=p.read_text();marker='# Inspect every transformed term reference';assert s.count(marker)==1
v={'__file__':str(p)};exec(compile(s.split(marker)[0],str(p),'exec'),v)
ts=v['ts'];mk=v['mk'];it=v['it'];N=v['N'];I=v['I'];Q=v['Q'];F=v['F'];fv=v['fv'];im=v['im'];both=v['both'];load=v['load'];C3=v['C'];X=v['X'];old=v['newf'];actual=v['canonical_fields']
PP='e6fe1ab797285e1019c49ab4f581d12ee6e4df23534232e02f88f17b3208d19d';UP='2b7f0c3c760222d6590cca99f8284b8f69859f609d588a74e342407a16c094bf';CP2='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
P=load(E/'native-c2-whole-p-linked-certificate.json',PP);U=load(K/'native-whole-c2-u-forward-linked-certificate.json',UP);C2=load(K/'native-c2-whole-witness-coordinate-certificate.json',CP2)
H={'P':it(P,P['output']),'U':it(U,U['output'])};expected={'P':(it(C2,7415),it(X,11490)),'U':(it(C2,18676),it(X,13199))}
for k,h in H.items():assert tuple(im(h))==expected[k]and fv(h)=={1,22}
@lru_cache(None)
def labs(j):
 a=ts[j]
 if a[0]=='NUM':assert a==('NUM',1);return frozenset()
 if a[0]=='R':return frozenset(ts[n][1]for n in a[1:])
 if a[0]=='I':return labs(a[1])|labs(a[2])
 assert a[0]=='Q';return labs(a[2])|{ts[a[1]][1]}
captures=[]
@lru_cache(None)
def sub(j,x,y):
 if x==y or x not in fv(j):return j
 a=ts[j]
 if a[0]=='R':return mk('R',*(N(y)if ts[n]==('NUM',x)else n for n in a[1:]))
 if a[0]=='I':return I(sub(a[1],x,y),sub(a[2],x,y))
 assert a[0]=='Q';z=ts[a[1]][1];b=a[2]
 if z==x:return j
 if z==y:
  fresh=1+max(labs(b)|{x,y});captures.append({'from':x,'to':y,'old_binder':z,'fresh':fresh,'body_free':sorted(fv(b))});b=sub(b,z,fresh);z=fresh
 return Q(z,sub(b,x,y))
dpool={}
def dint(a):
 if a not in dpool:dpool[a]=len(dpool)
 return dpool[a]
@lru_cache(None)
def db(j,scope=()):
 a=ts[j]
 if a[0]=='NUM':assert a==('NUM',1);return dint(('F',))
 if a[0]=='I':return dint(('I',db(a[1],scope),db(a[2],scope)))
 if a[0]=='Q':return dint(('Q',db(a[2],(ts[a[1]][1],)+scope)))
 assert a[0]=='R'
 def lab(i):n=ts[i][1];return('B',scope.index(n))if n in scope else('V',n)
 return dint(('R',lab(a[1]),lab(a[2])))
comparisons={}
for k,h in H.items():
 n=len(captures);specialized=sub(h,22,23);a,b=im(specialized);assert fv(specialized)=={1,23}
 comparisons[k]={'specialization_captures':captures[n:],'old_side_literal':a==old[k],'old_side_binding_equivalent':db(a)==db(old[k]),'canonical_side_literal':b==actual[k],'canonical_side_binding_equivalent':db(b)==db(actual[k]),'specialized_free':sorted(fv(specialized))}
 assert comparisons[k]['old_side_binding_equivalent']and comparisons[k]['canonical_side_binding_equivalent']
 # Count distinct source comparison tasks, not proof rows or runtime cost.
 for label,left,right in(('old_input_debt',old[k],a),('canonical_output_debt',b,actual[k])):
  counts=Counter();renames=Counter();blocked=[]
  @lru_cache(None)
  def cmp(x,y):
   assert time.monotonic()-START<25
   if x==y:counts['literal_identity']+=1;return
   ax,ay=ts[x],ts[y]
   if ax[0]!=ay[0]:blocked.append(['tag',ax[0],ay[0]]);return
   if ax[0]=='I':counts['implication']+=1;cmp(ax[1],ay[1]);cmp(ax[2],ay[2]);return
   if ax[0]=='Q':
    u,w=ts[ax[1]][1],ts[ay[1]][1]
    if u==w:counts['same_binder']+=1;cmp(ax[2],ay[2]);return
    counts['changed_binder']+=1;renames[u,w]+=1
    if w in fv(ax[2])-{u}:blocked.append(['capture_requires_detour',u,w]);return
    cmp(sub(ax[2],u,w),ay[2]);return
   blocked.append(['unmatched_atom',ax,ay])
  cmp(left,right)
  comparisons[k][label]={'counts':dict(counts),'renamings':[[a,b,n]for(a,b),n in sorted(renames.items())],'blocked':blocked}
# The two smallest possible leaves have exact concrete guard-valid schema calls.
DP='c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089';D=load(OWN/'native-domain-probe-schema-certificate.json',DP)
sc=next(t for t in D['templates']if t['name']=='domainProbe2ToFresh');assert not sc['guards']
def instantiate(j,args):
 bindings=dict(zip(sc['parameters'],args))
 @lru_cache(None)
 def go(i):
  if i in bindings:return bindings[i]
  a=D['terms'][i]
  if a[0]=='NUM':return N(a[1])
  return mk(a[0],go(a[1]),go(a[2]))
 return go(j)
domain_calls=[]
for key,row,probe in(('Drow',23,24),('Dsupport',24,25)):
 args=(N(row),N(probe));assert instantiate(sc['output'],args)==I(old[key],actual[key]);gd=[]
 for a,b in sc['disequalities']:
  aa,bb=ts[instantiate(a,args)],ts[instantiate(b,args)];assert aa[0]==bb[0]=='NUM'and aa[1]!=bb[1];gd.append([aa[1],bb[1]])
 domain_calls.append({'field':key,'schema':'domainProbe2ToFresh','actuals':[row,probe],'guards':gd,'source_to_target_literal':True})
# Well only: a direct alpha/probe child remains required, but no different witness is needed.
assert fv(old['Well'])==fv(actual['Well'])=={1,23,24}and db(old['Well'])==db(actual['Well'])
# A finite label cycle can avoid the large canonical-side alpha debt at the source level.
# This is NOT yet an admissibility theorem or a reconstructed proof certificate.
permutation={n:n+1 for n in range(22,64)};permutation[64]=22
assert len(set(permutation.values()))==43 and set(permutation)==set(permutation.values())
@lru_cache(None)
def shifted(j):
 a=ts[j]
 if a[0]=='NUM':return N(permutation.get(a[1],a[1]))
 return mk(a[0],shifted(a[1]),shifted(a[2]))
shift_options={}
for k,h in H.items():
 a,b=im(shifted(h));assert fv(shifted(h))=={1,23}
 shift_options[k]={'canonical_output_literal':b==actual[k],'old_input_literal':a==old[k],'old_input_binding_equivalent':db(a)==db(old[k]),'whole_proof_reconstruction_required':True}
 assert shift_options[k]['canonical_output_literal']and shift_options[k]['old_input_binding_equivalent']
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'SOURCE_ONLY_C3_OUTPUT_REUSE_INVENTORY','reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'C3_coordinate_sha256':v['CP'],'canonical_X0_sha256':v['XP'],'C2_P_sha256':PP,'C2_U_sha256':UP,'C2_coordinate_sha256':CP2,'source_witnesses':[23,24],'canonical_fields':v['canonical_ids'],'P_U_comparisons':comparisons,'direct_domain_schema_sha256':DP,'direct_domain_calls':domain_calls,'finite_cycle_22_to_64_source_only':shift_options,'Well_literal':old['Well']==actual['Well'],'Well_binding_equivalent':True,'shared_nodes':len(ts),'seconds':time.monotonic()-START,'scope':'Source equality/binding and exact guarded-call interface only. No native replay or new proof; paid specialization and both alpha-debt directions remain mandatory.'}
assert time.monotonic()-START<25
with(OWN/'c3-output-reuse-source-inventory-v2.json').open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({'status':report['status'],'reader_sha256':report['reader_sha256'],'finite_cycle':shift_options,'shared_nodes':len(ts),'seconds':report['seconds']},indent=2))