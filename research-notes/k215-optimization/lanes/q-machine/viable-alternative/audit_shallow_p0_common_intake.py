"""Exact common P0 intake and minimal capture audit; no new endpoint proof."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,json,hashlib,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus';start=time.monotonic()
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
OP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
O=load(K/'native-c2-whole-witness-coordinate-certificate.json',OP);X=load(K/'x0-full-definition-block-v1.json',XP)
p=K/'build_native_recursive_example.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='03b85864995b80f6248d2ae93c03b2bc5b3f4ea2aa587be18bf1f2ce9fddb5b3'
exec(compile(ast.Module(body=[q for q in ast.parse(p.read_text()).body if isinstance(q,ast.FunctionDef)and q.name in('labs','fv','subst')],type_ignores=[]),str(p),'exec'))
def parser(c):
 t=c['terms']
 @lru_cache(None)
 def go(j):
  z=t[j]
  if z==['NUM',1]:return ('F',)
  if z[0]=='R':assert all(t[i][0]=='NUM'and t[i][1]>0 for i in z[1:]);return ('R',t[z[1]][1],t[z[2]][1])
  if z[0]=='I':return ('I',go(z[1]),go(z[2]))
  assert z[0]=='Q'and t[z[1]][0]=='NUM';return ('Q',t[z[1]][1],go(z[2]))
 return go
po,px=parser(O),parser(X);F=('F',)
def arr(a):assert a[0]=='I';return a[1:]
def both(a):i,f=arr(a);assert f==F;x,ny=arr(i);y,f=arr(ny);assert f==F;return x,y
def clauses(a):
 out=[]
 for _ in range(10):x,a=both(a);out.append(x)
 out.append(a);return out
def pfields(a):
 labels=[];domains=[]
 for _ in range(2):assert a[0]=='Q';labels.append(a[1]);d,a=arr(a[2]);domains.append(d)
 well,a=arr(a);sub,p0=arr(a);return labels,domains,well,sub,p0
oldP=po(7415);newP=px(11490);old=pfields(oldP);new=pfields(newP)
assert old[0]==[17,20]and new[0]==[24,25]
assert old[1]==[po(7413),po(7408)]and old[2:]==(po(7398),po(7403),po(7385))
assert new[1]==[px(34),px(375)]and new[2:]==(px(9788),px(10738),px(11484))
oldclauses=clauses(old[4]);newclauses=clauses(new[4]);oldids=[6617,6649,6716,6756,6798,6875,6941,7015,7161,7244,7355];newids=[10767,10799,10970,11010,11048,11082,11148,11188,11292,11398,11454]
assert oldclauses==list(map(po,oldids))and newclauses==list(map(px,newids))
# Independent explicit capture traversal agrees with the pinned substitution.
capture=[]
def traced(a,x,y,path=()):
 if x==y or a[0]=='F':return a
 if a[0]=='R':return ('R',*(y if z==x else z for z in a[1:]))
 if a[0]=='I':return ('I',traced(a[1],x,y,path+('L',)),traced(a[2],x,y,path+('R',)))
 z,b=a[1:]
 if z==x or x not in fv(b):return a
 if z!=y:return ('Q',z,traced(b,x,y,path+('B',)))
 w=max({x,y}|set(labs(b)))+1;capture.append({'path':''.join(path),'old_binder':z,'fresh_binder':w,'request':[x,y]})
 return ('Q',w,traced(traced(b,y,w,path+('fresh',)),x,y,path+('B',)))
common=traced(old[4],17,24);assert common==subst(old[4],17,24);commonclauses=clauses(common)
assert commonclauses==[subst(a,17,24)for a in oldclauses]
assert len(capture)==1 and capture[0]['old_binder']==24 and capture[0]['fresh_binder']==101
assert oldclauses[10]==('Q',24,po(7354))and commonclauses[10]==('Q',101,subst(subst(po(7354),24,101),17,24))
assert 24 in labs(oldclauses[10])and 24 not in fv(oldclauses[10])and 17 in fv(po(7354))
assert max({17,24}|set(labs(po(7354))))+1==101
# Definition-only naive substitution demonstrably captures the free source row.
def naive(a,x,y):
 if a[0]=='F':return a
 if a[0]=='R':return ('R',*(y if z==x else z for z in a[1:]))
 if a[0]=='I':return ('I',naive(a[1],x,y),naive(a[2],x,y))
 return a if a[1]==x else('Q',a[1],naive(a[2],x,y))
bad=naive(oldclauses[10],17,24);assert bad!=commonclauses[10]and fv(bad)=={1}and fv(commonclauses[10])=={1,24}
for a,b in zip(oldclauses[:10],commonclauses[:10]):assert naive(a,17,24)==b
pins=['fb09b3ea22f6d8a8e8b73d6bbead08884bf5acba3b10b64e29b0ca1cbb293993','a7f33bed4da7795c6462c7f8688c7ef69f54fe99806949ec736615b19592d874','bb24a65af218c6ed1f2dbeab83b2378558245ecb8c0d83c4b2430bafaac780f6','13a41a0ce77813b15e444d5e3121614e34864073dd839f9b5232c6e604cf5d70','e85502ee6631cb6d93b8d66fa309fc9f5aa14d3eb1a489a9dfe1877522da5440','3b3479b62d496c277258d19157f071986c900204a0199a33e486d35ab7bcc9e7','8b4ff2f143f333ef2afd5b3d0f43cdc86142dd36edddadf7b6149ba7dc442c6d','a32db873b96579e1cc5d49272016f7423c0ca8b2f629d02fc022968ece942691']
intake=[]
for i,pin in enumerate(pins):
 path=E/('native-actual-c2-p-gamma4-conversion-certificate.json'if i==4 else f'native-c2-gamma{i}-linked-certificate.json');c=load(path,pin);pc=parser(c)
 if i==4:
  sc=next(s for s in c['templates']if s['name']==c['roots'][0]);out=pc(sc['output'])
 else:out=pc(c['output'])
 assert out==('I',commonclauses[i],newclauses[i]);intake.append({'index':i,'certificate_sha256':pin,'input_matches_common_P0':True,'output_matches_literal_P0':True})
# Exact outer-alpha shape; this is a source specification, not its native proof.
assert 24 not in fv(oldP[2])-{17};first=('Q',24,subst(oldP[2],17,24));d24,q20=arr(first[2]);assert q20[0:2]==('Q',20)
assert 25 not in fv(q20[2])-{20};second=('Q',24,('I',d24,('Q',25,subst(q20[2],20,25))))
aligned=pfields(second);assert aligned[0]==[24,25]and aligned[4]==common and 20 not in fv(common)and subst(common,20,25)==common
assert aligned[2]==subst(subst(po(7398),17,24),20,25)and aligned[3]==subst(po(7403),17,24)
# Existing exact guard interfaces line up with the single common aligned P.
sb=load(E/'native-actual-c2-p-subset-conversion-certificate.json','7469577da4bb669742505b042982ba9d4cba970aac7334b13b2d93c6a0104a23');sc=next(s for s in sb['templates']if s['name']==sb['roots'][0]);assert parser(sb)(sc['output'])==('I',new[3],aligned[3])
w=load(H/'native-u-input-well24support25-certificate.json','516eda7541ff4751c5f7db988c6ca1a2f28b13edd940b861502d410e5bb2bf71');sc=next(s for s in w['templates']if s['name']=='actual9788ToOldWell24Support25');assert parser(w)(sc['output'])==('I',new[2],aligned[2])
ds=load(H/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089')
for i,n in enumerate((24,25)):
 sc=next(s for s in ds['templates']if s['name']==f'domain{n}_toFixed');assert parser(ds)(sc['output'])==('I',new[1][i],aligned[1][i])
def fingerprint(a):return hashlib.sha256(repr(a).encode()).hexdigest()
assert time.monotonic()-start<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'EXACT_COMMON_P0_AND_OUTER_P_SOURCE_INTAKE_PASS','old_P':7415,'old_P0':7385,'literal_P':11490,'literal_P0':11484,'old_Gamma_ids':oldids,'literal_Gamma_ids':newids,'whole_substitution':[17,24],'capture_events':capture,'capture_source_Q':7355,'capture_source_body':7354,'Gamma10_common_input_fingerprint':fingerprint(commonclauses[10]),'common_P0_fingerprint':fingerprint(common),'naive_Gamma10_free_labels':sorted(fv(bad)),'correct_Gamma10_free_labels':sorted(fv(commonclauses[10])),'completed_clause_intake':intake,'outer_alpha_steps':[[17,24],[20,25]],'support_step_leaves_common_P0_unchanged':True,'guard_interfaces_match':True,'residual_obligations':['Gamma8/9/10 forward clauses with exact common inputs','right-associated11-clause native conjunction assembly','paid oldP7415 outer17->24 alpha including Gamma10 fresh101','paid aligned support20->25 alpha under outer24','native implication/quantifier assembly consuming exact D/Well/Subset maps'],'seconds':time.monotonic()-start,'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Source/interface audit only; accepted0..7 proofs are not replayed again and no full P0/P proof is asserted.'}
with(H/'shallow-p0-common-intake-and-capture-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
