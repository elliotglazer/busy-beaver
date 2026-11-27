"""Independent source-only enclosing route audit. No proof producer import/replay."""
from pathlib import Path
from functools import lru_cache
import hashlib,json,time
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
K='lanes/k-schema/viable-alternative/';E='lanes/equality-seed/full-q-n-calculus/';inputs={}
def load(path,pin):
 raw=(W/path).read_bytes();assert hashlib.sha256(raw).hexdigest()==pin and len(raw)<3*1048576
 d=json.loads(raw);assert len(d.get('terms',[]))<50000;inputs[path]={'sha256':pin,'bytes':len(raw),'terms':len(d.get('terms',[]))};return d
def pintext(path):
 p=W/path;inputs[path]={'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'bytes':p.stat().st_size}
 return p.read_text(encoding='utf-8-sig')
X=load(K+'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')
C1=load(K+'native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86')
C3=load(K+'native-c3-whole-witness-coordinate-certificate.json','cbfbe4a088cc0a1b9f44805953fd80bfd9ab24bf8321e9ebe2c645d6b5682e44')
PART=load(K+'native-c1-partial-canonical-same-witness-linked-certificate.json','7469e9f8642fec4f0ffbef9eec5d306eb18c22f73e5b283ddab354ac1af3d4df')
CP=load(E+'native-c1-whole-p-linked-certificate.json','0540d0b66f2590629bba771531cd394f490d1a71f3514239ccfa58d2356c7886')
H=load(E+'native-whole-c2-u-free27-application-linked-certificate.json','42ff49e32c11a09e29d0916410d9d0b4c4973ee4e4c45b539450c164029e1ea9')
SP=load(E+'native-whole-c2-u-specialization22-to27-linked-certificate.json','aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6')
JOIN=load('lanes/integration/q-specialized-u-to-canonical/native-specialized-u-to-canonical-linked-certificate.json','129b04e1c6ed6295ae8a6365b9ee5f02144a57f6824f3595b5afb4bf6dcf20b9')
FULL2=load(K+'native-full-c2-constant-linked-certificate.json','fb3c965e6c0a4be7024f5d95c846a89a5902eb3c39fdcb6fb2489a7d2c6cc57a')
for path in [K+'x0-full-definition-assembly-interface.txt',K+'x0-assembly-same-binder-vacuity-addendum.txt',E+'c1-complete-assembly-frontier.txt','lanes/integration/q-old-side-next-source-intake/handoff.txt','lanes/integration/pra-proof-translation-technique-review/ui-normal-form-consumer/pra-positive-alpha-comparison-corollary.txt','review/q218-c2-and-u27-accepted-20261113T154631Z.json','review/q-specialized-u-to-canonical-accepted-20261119.json']:pintext(path)
t=[];ix={}
def node(*r):
 if r not in ix:ix[r]=len(t);t.append(r)
 return ix[r]
def importer(d):
 refs={}
 @lru_cache(None)
 def go(j):
  r=d['terms'][j];assert r[0]in('NUM','R','I','Q')
  if r[0]=='NUM':assert len(r)==2 and type(r[1])is int and r[1]>0;k=node(*r)
  else:
   assert len(r)==3 and all(type(x)is int and 0<=x<j for x in r[1:]);k=node(r[0],go(r[1]),go(r[2]))
  refs.setdefault(k,j);return k
 go.refs=refs;return go
xi,ci,ti,pi,cpi,hi,si,ji,f2i=map(importer,[X,C1,C3,PART,CP,H,SP,JOIN,FULL2])
F=node('NUM',1);N=lambda x:node('NUM',x);I=lambda a,b:node('I',a,b);Q=lambda x,b:node('Q',N(x),b);R=lambda x,y:node('R',N(x),N(y));neg=lambda a:I(a,F);And=lambda a,b:neg(I(a,neg(b)));Ex=lambda x,b:neg(Q(x,neg(b)))
def imp(j):assert t[j][0]=='I';return t[j][1:]
def both(j):
 a,f=imp(j);assert f==F;a,b=imp(a);b,f=imp(b);assert f==F;return a,b
def ad(j,v):assert t[j][0]=='Q'and t[t[j][1]]==('NUM',v);return imp(t[j][2])
def ex(j,v):
 q,f=imp(j);assert f==F and t[q][0]=='Q'and t[t[q][1]]==('NUM',v);b,f=imp(t[q][2]);assert f==F;return b
def root(d):return d['output']if'output'in d else next(s['output']for s in d['templates']if s['name']==d['roots'][0])
def chain(j,n):
 a=[]
 for _ in range(n-1):v,j=both(j);a.append(v)
 return a+[j]
def ands(xs):
 j=xs[-1]
 for a in reversed(xs[:-1]):j=And(a,j)
 return j
@lru_cache(None)
def fv(j):
 r=t[j]
 if r[0]=='NUM':assert r[1]==1;return frozenset()
 if r[0]=='R':return frozenset(t[k][1]for k in r[1:])
 if r[0]=='I':return fv(r[1])|fv(r[2])
 return fv(r[2])-{t[r[1]][1]}
@lru_cache(None)
def labs(j):
 r=t[j]
 if r[0]=='NUM':return frozenset()
 if r[0]=='R':return frozenset(t[k][1]for k in r[1:])
 if r[0]=='I':return labs(r[1])|labs(r[2])
 return labs(r[2])|{t[r[1]][1]}
# Exact nearest-binder incidence, with disjoint free/bound tags and protected F.
pool={}
def intern(row):
 if row not in pool:pool[row]=len(pool)
 return pool[row]
@lru_cache(None)
def db(j,stack=()):
 r=t[j]
 if r[0]=='NUM':assert r[1]==1;return intern(('F',))
 if r[0]=='R':
  def op(v):return ('B',stack.index(v))if v in stack else('V',v)
  return intern(('R',op(t[r[1]][1]),op(t[r[2]][1])))
 if r[0]=='I':return intern(('I',db(r[1],stack),db(r[2],stack)))
 v=t[r[1]][1];assert v>0;return intern(('Q',db(r[2],(v,)+stack)))
pairs={}
def cmp(name,a,b):
 same=db(a)==db(b);pairs[name]={'literal_equal':a==b,'AlphaEqR':same,'free_left':sorted(fv(a)),'free_right':sorted(fv(b))};return same
def closure(rootid,sequence,im):
 j=im(rootid);out=[]
 for v,n in sequence:
  d,j=ad(j,v);gs=[]
  for _ in range(n):g,j=imp(j);gs.append(g)
  out.append({'binder':v,'domain':im.refs[d],'guard_ids':[im.refs[g]for g in gs]})
 return j,out
def typedoutput(j,a,b):
 d,j=both(ex(j,a));ds,j=both(ex(j,b));return [d,ds]+chain(j,5)
EC=xi(X['roots']['EmptyClass_X17']);CL=xi(X['roots']['Class_X17'])
c1matrix,c1outer=closure(X['roots']['X0Composition_X17'],[(19,0),(20,4),(21,0),(22,4),(23,0),(24,3),(25,0),(26,3)],xi)
c1fun,c1out=imp(c1matrix);cf1,cf2=both(c1fun);c1fields=typedoutput(c1out,27,28)
assert [xi.refs[j]for j in c1fields]==[589,594,2210,7079,9325,9385,9402]
ph,po=imp(pi(root(PART)));assert ph==And(EC,cf1);pfields=typedoutput(po,27,28)
assert all(pfields[i]==c1fields[i]for i in [0,1,2,5,6])
assert pfields[3]==ci(7415)and pfields[4]==ci(18676)
assert cpi(root(CP))==I(pfields[3],c1fields[3])
oldsp,newsp=imp(hi(root(H)));newsp2,finalu=imp(ji(root(JOIN)));assert newsp==newsp2 and finalu==c1fields[4]and oldsp==si(4047)
cmp('C1_oldP7415_to_canonicalP7079',pfields[3],c1fields[3])
cmp('C1_oldU18676_to_canonicalU9325',pfields[4],c1fields[4])
cmp('C1_partial_same_witness_to_canonical_output',po,c1out)
cmp('C1_partial_theorem_to_C1_whole_clause',pi(root(PART)),xi(X['roots']['X0Composition_X17']))
assert f2i(root(FULL2))==I(EC,xi(X['roots']['X0Constant_X17']))
# Exact C3 current-domain and supplied same-witness interfaces.
c3matrix,c3outer=closure(X['roots']['X0Inverse_X17'],[(19,0),(20,4),(21,0),(22,3)],xi)
c3bij,c3out=imp(c3matrix);c3fields=typedoutput(c3out,23,24)
oldpre,oldout=imp(ti(root(C3)));oec,obij=both(oldpre)
od,j=both(ex(oldout,23));typed,tail=both(ex(j,24));td=chain(typed,7);ot=chain(tail,2)
projected=Ex(23,And(od,Ex(24,ands(td[:4]+ot))))
assert sorted(fv(projected))==sorted(fv(c3out))
for name,a,b in [('C3_EmptyClass',oec,EC),('C3_Bij_input_canonical_to_old',c3bij,obij),('C3_projected_same_witness_to_canonical_output',projected,c3out)]:cmp(name,a,b)
for name,a,b in zip(['D23','D24','Well','P','U','Bij_output','Inverse_graph'],[od]+td[:4]+ot,c3fields):cmp('C3_'+name,a,b)
cmp('C3_raw_witness_output_to_canonical_output',oldout,c3out)
# Literal X0 grouping and the separately active-depth current-domain closure.
c1=xi(X['roots']['X0Composition_X17']);c2=xi(X['roots']['X0Constant_X17']);c3=xi(X['roots']['X0Inverse_X17']);x0=xi(X['roots']['X0_X17']);openimp=xi(X['roots']['EmptyClassImpliesX0_X17'])
assert x0==And(CL,And(c1,And(c2,c3)))and openimp==I(And(CL,EC),x0)
closedbody,closedouter=closure(X['roots']['AllCurrentRelationsEmptyClassImpliesX0'],[(19,0),(20,3)],xi)
cmp('X0_closed_Q17_open_to_Q19_active_depth_body',Q(17,openimp),Q(19,closedbody))
cmp('X0_open_to_closed_current_domain',openimp,xi(X['roots']['AllCurrentRelationsEmptyClassImpliesX0']))
# Actual formula guards and binding checks, no proof inference from these booleans.
assert all(v not in fv(EC)for v in range(19,27));vacuity={str(v):{'not_free':v not in fv(EC),'occurs_bound':v in labs(EC)}for v in range(19,27)}
assert 19 in labs(EC)and 24 in labs(EC)
controls=[]
def reject(name,test):assert not test,name;controls.append(name)
reject('free labels cannot be renamed',db(R(17,20))==db(R(19,20)))
reject('nearest binder cannot be changed',db(Q(3,Q(4,R(3,4))))==db(Q(3,Q(4,R(4,4)))))
reject('F cannot become an R atom',db(F)==db(R(1,1)))
reject('same witness cannot lose support domain',cmp('_control_drop_support',Ex(27,And(c1fields[0],Ex(28,ands(c1fields[2:])))),c1out))
reject('same witness cannot lose U',cmp('_control_drop_U',Ex(27,And(c1fields[0],Ex(28,ands(c1fields[1:4]+c1fields[5:])))),c1out))
reject('final Fun conjunction cannot lose second graph',db(cf1)==db(c1fun))
reject('X0 cannot lose Class conjunct',db(x0)==db(And(c1,And(c2,c3))))
reject('partial output does not prove an outer C1 clause',pairs['C1_partial_theorem_to_C1_whole_clause']['AlphaEqR'])
reject('raw inverse output requires projection',pairs['C3_raw_witness_output_to_canonical_output']['AlphaEqR'])
reject('current domain closure is not literal alpha of open endpoint',pairs['X0_open_to_closed_current_domain']['AlphaEqR'])
for k in list(pairs):
 if k.startswith('_control_'):del pairs[k]
source_map={'C1':{'root':X['roots']['X0Composition_X17'],'outer':c1outer,'final_fun_premise':xi.refs[c1fun],'fun_conjuncts':[xi.refs[cf1],xi.refs[cf2]],'output':xi.refs[c1out],'witnesses':[27,28],'fields':[xi.refs[j]for j in c1fields],'partial_output_node':PART['definitions']['PartiallyCanonicalSameWitness'],'EC':X['roots']['EmptyClass_X17']},'C3':{'root':X['roots']['X0Inverse_X17'],'outer':c3outer,'final_Bij_input':xi.refs[c3bij],'output':xi.refs[c3out],'witnesses':[23,24],'canonical_fields':[xi.refs[j]for j in c3fields],'old_witness_root':root(C3),'old_premise':ti.refs[oldpre],'old_EmptyClass':ti.refs[oec],'old_Bij_input':ti.refs[obij],'old_projected_fields':[ti.refs[j]for j in [od]+td[:4]+ot],'discarded_old_fields':[ti.refs[j]for j in td[4:]],'projection_is_required_not_an_alpha_step':True},'X0':{'roots':X['roots'],'grouping':'Class AND (C1 AND (C2 AND C3))','closed_current_domain_outer':closedouter,'closed_inner_body':xi.refs[closedbody],'outer_EC_vacuity':vacuity},'existing_U_chain':{'old_C1_U':18676,'candidate_alpha_target_old_specialized':4047,'H27_output':H['output'],'join_output':JOIN['output'],'join_target':9325,'whole_alpha_candidate_can_replace_chain_only_after_generic_theorem_and_exact_instance_review':True},'C2':{'actual_saved_output':FULL2['output'],'exact_endpoint':'EmptyClass284 -> C2_13472','root_acceptance_record':'review/q218-c2-and-u27-accepted-20261113T154631Z.json','replayed_now':False}}
report={'status':'SOURCE_ONLY_ENCLOSING_ROUTE_AUDIT_NOT_PROOF','checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'inputs':inputs,'source_map':source_map,'exact_binding_comparisons':pairs,'negative_controls':controls,'runtime_seconds':time.monotonic()-START,'preparation_allowance_seconds':12.0,'native_replays':0,'generated_native_certificates':0,'scope':'Candidate mathematical alpha-consumer lemmas only. No pending theorem accepted; no enclosing theorem inferred from a subformula match. No full C1/C3/X0, numeric compiler, machine or kernel claim.'}
report['aggregate_bounded_seconds']=12+report['runtime_seconds'];assert report['aggregate_bounded_seconds']<25
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
(HERE/'source-route-audit.json').open('xb').write(raw)
print(json.dumps({'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'aggregate_bounded_seconds':report['aggregate_bounded_seconds'],'pairs':{k:v['AlphaEqR']for k,v in pairs.items()},'source_map':source_map},indent=2))
