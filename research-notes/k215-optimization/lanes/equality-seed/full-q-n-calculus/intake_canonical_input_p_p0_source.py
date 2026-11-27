"""Source-only intake. No native replay and no new logical proof are performed."""
from pathlib import Path
from functools import lru_cache
import json,hashlib,time
START=time.monotonic();H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';QM=W/'lanes/q-machine/viable-alternative'
inputs=[]
def load(p,pin=None):
 raw=p.read_bytes();sha=hashlib.sha256(raw).hexdigest();assert len(raw)<3*1048576
 if pin:assert sha==pin,(p,sha)
 c=json.loads(raw);assert len(c.get('terms',[]))<50000
 inputs.append({'path':str(p.relative_to(W)).replace('\\','/'),'sha256':sha,'bytes':len(raw),'terms':len(c.get('terms',[]))});return c
XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';UP='ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7';DP='d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148'
x=load(K/'x0-full-definition-block-v1.json',XP);u=load(H/'native-canonical-u-existsupport4097-to32-linked-certificate.json',UP);d=load(H/'native-canonical-u-four-domain-arrows-certificate.json',DP)
t=[];ix={}
def mk(*a):
 if a not in ix:assert len(t)<50000;ix[a]=len(t);t.append(a)
 return ix[a]
def importer(c):
 @lru_cache(None)
 def go(j):
  a=c['terms'][j];return mk(*a)if a[0]in('NUM','VAR')else mk(a[0],go(a[1]),go(a[2]))
 return go
N=lambda n:mk('NUM',n);I=lambda a,b:mk('I',a,b);Q=lambda z,a:mk('Q',N(z),a);F=N(1)
NEG=lambda a:I(a,F);AND=lambda a,b:NEG(I(a,NEG(b)));EX=lambda z,a:NEG(Q(z,NEG(a)))
def imp(j):assert t[j][0]=='I';return t[j][1:]
def both(j):a,f=imp(j);assert f==F;a,nb=imp(a);b,f=imp(nb);assert f==F;return a,b
def allD(j,z=None):
 a=t[j];assert a[0]=='Q';v=t[a[1]][1];assert z is None or v==z
 dr,b=imp(a[2]);return v,dr,b
def exD(j,z=None):
 a,f=imp(j);assert f==F and t[a][0]=='Q';v=t[t[a][1]][1];assert z is None or v==z
 b,f=imp(t[a][2]);assert f==F;dr,b=both(b);return v,dr,b
@lru_cache(None)
def fv(j):
 a=t[j]
 if a[0]=='NUM':return frozenset()
 if a[0]in('R','E'):return frozenset(t[k][1]for k in a[1:])
 if a[0]=='I':return fv(a[1])|fv(a[2])
 assert a[0]=='Q';return fv(a[2])-{t[a[1]][1]}
@lru_cache(None)
def labs(j):
 a=t[j]
 if a[0]=='NUM':return frozenset()
 if a[0]in('R','E'):return frozenset(t[k][1]for k in a[1:])
 if a[0]=='I':return labs(a[1])|labs(a[2])
 assert a[0]=='Q';return labs(a[2])|{t[a[1]][1]}
@lru_cache(None)
def sh(j):
 a=t[j]
 s=json.dumps(list(a),separators=(',',':'))if a[0]in('NUM','VAR')else json.dumps([a[0],sh(a[1]),sh(a[2])],separators=(',',':'))
 return hashlib.sha256(s.encode()).hexdigest()
EV=[]
@lru_cache(None)
def sub(j,a,b):
 z=t[j]
 if z[0]=='NUM':return j
 if z[0]in('R','E'):return mk(z[0],*[N(b if t[k][1]==a else t[k][1])for k in z[1:]])
 if z[0]=='I':return I(sub(z[1],a,b),sub(z[2],a,b))
 assert z[0]=='Q';v=t[z[1]][1];q=z[2]
 if v==a or a not in fv(q):return j
 if v==b:
  fresh=1+max(labs(q)|{a,b});EV.append({'input_node_hash':sh(j),'replace_free':a,'by':b,'captured_binder':v,'fresh':fresh});q=sub(q,v,fresh);v=fresh
 return Q(v,sub(q,a,b))
def fields(j):
 _,dr,j=allD(j,29);_,ds,j=allD(j,30);ws,j=imp(j);ps,j=imp(j);_,dt,j=exD(j,31);_,du,j=exD(j,32);wt,j=both(j);pt,un=both(j);return [dr,ds,ws,ps,dt,du,wt,pt,un]
def pparts(j):
 r,dr,b=allD(j);s,ds,b=allD(b);well,b=imp(b);subset,p0=imp(b);return r,s,dr,ds,well,subset,p0
def clauses(j):
 out=[]
 for _ in range(10):a,j=both(j);out.append(a)
 return out+[j]
xi,ui,di=importer(x),importer(u),importer(d)
# Literal path in the entire immutable C1 formula, not an isolated assumed U.
assert 9457 in x['roots'].values()
@lru_cache(None)
def path_to(j,target):
 if j==target:return ()
 a=t[j]
 if a[0]in('NUM','VAR'):return None
 for k in(1,2):
  p=path_to(a[k],target)
  if p is not None:return (k,)+p
 return None
c1path=path_to(xi(9457),xi(9325));assert c1path is not None
OLDU=ui(u['definitions']['OutputWholeU']);NEWU=xi(9325);old,new=fields(OLDU),fields(NEWU)
assert old==[di(j)for j in d['definitions']['old_fields']]
assert new==[xi(j)for j in(723,728,3209,8084,1006,1011,4246,9292,9301)]
pp,op=pparts(new[3]),pparts(old[3]);assert pp[:2]==(31,32)and op[:2]==(26,27)
assert pp[-1]==xi(8078)and op[-1]==di(1836)
EV.clear();COMMON=sub(pp[-1],31,26);COMMON_EVENTS=list(EV);EV.clear();assert sub(COMMON,32,27)==COMMON;SUPPORT_EVENTS=list(EV)
cs,ts=clauses(COMMON),clauses(op[-1]);origids=[7146,7178,7436,7476,7503,7537,7603,7669,7886,7992,8048];targetids=[793,825,1092,1132,1246,1295,1361,1427,1644,1750,1806]
assert all(a==sub(xi(i),31,26)for a,i in zip(cs,origids))and ts==list(map(di,targetids))
KINDS=[['relation'],['relation'],['relation','relation'],['relation','relation'],[],['object','object'],['relation'],['relation'],['relation','relation'],['relation','relation'],['relation','relation']]
SEM=['source AND parameter App(x,y)','source AND NOT parameter App(x,y)','source AND (parameter A App(x,y) OR parameter B App(x,y))','source AND (parameter A App(x,y) AND parameter B App(x,y))','source AND neighborhood equality of x,y','source AND NOT (neighborhood(x,object1) AND neighborhood(y,object2))','source AND parameter App(x,x)','source AND parameter App(y,y)','source AND exists-domain z (A App(z,z) AND B App(z,y))','source AND exists-domain z (A App(z,z) AND B App(x,z))','source AND exists-domain z (A App(x,z) AND B App(x,z))']
def outline(j,kinds):
 pars=[]
 for kind in kinds:
  r,dr,j=allD(j);p={'kind':kind,'row_or_object':r,'domain':dr}
  if kind=='relation':s,ds,j=allD(j);well,j=imp(j);p.update(support=s,support_domain=ds,well=well)
  pars.append(p)
 r,dr,j=exD(j);s,ds,j=exD(j);well,flt=both(j);mx,dx,b=allD(flt);my,dy,mat=allD(b)
 return {'parameters':pars,'output_row':r,'output_support':s,'output_domains':[dr,ds],'output_well':well,'filter':flt,'members':[mx,my],'member_domains':[dx,dy],'matrix':mat}
def alphaQ(j,n):
 a=t[j];assert a[0]=='Q';z=t[a[1]][1];return Q(n,sub(a[2],z,n))
def alphaEx(j,n):
 a,f=imp(j);assert f==F and t[a][0]=='Q';z=t[t[a][1]][1];b,f=imp(t[a][2]);assert f==F;return EX(n,sub(b,z,n))
def align_selected_prefix(j,kinds,target):
 def oneQ(v,n,cont):
  q=alphaQ(v,n);_,dd,body=allD(q,n);return Q(n,I(dd,cont(body)))
 def oneEx(v,n,cont):
  q=alphaEx(v,n);_,dd,body=exD(q,n);return EX(n,AND(dd,cont(body)))
 def go(v,k):
  if k==len(kinds):return oneEx(v,target['output_row'],lambda b:oneEx(b,target['output_support'],lambda z:z))
  p=target['parameters'][k]
  if kinds[k]=='object':return oneQ(v,p['row_or_object'],lambda b:go(b,k+1))
  def tail(b):w,b=imp(b);return I(w,go(b,k+1))
  return oneQ(v,p['row_or_object'],lambda b:oneQ(b,p['support'],tail))
 return go(j,0)
def info(j):return {'node':j,'structural_sha256':sh(j),'free_labels':sorted(fv(j))}
def outline_json(o):
 z=dict(o);z['parameters']=[dict(p)for p in o['parameters']]
 for p in z['parameters']:
  for key in('domain','support_domain','well'):
   if key in p:p[key]=info(p[key])
 for key in('output_well','filter','matrix'):z[key]=info(o[key])
 for key in('output_domains','member_domains'):z[key]=[info(v)for v in o[key]]
 return z
rows=[];aligned=[]
for k,(a,b)in enumerate(zip(cs,ts)):
 assert fv(a)==fv(b)=={1,26}
 sa,ta=outline(a,KINDS[k]),outline(b,KINDS[k]);EV.clear();aa=align_selected_prefix(a,KINDS[k],ta);events=list(EV);aligned.append(aa)
 rows.append({'index':k,'source_position':{'whole_X0_P':8084,'P0':8078,'original_conjunct':origids[k],'then_whole_free_substitution':[31,26]},'target_position':{'field_intake_P':d['definitions']['old_fields'][3],'P0':1836,'conjunct':targetids[k]},'source':info(a),'target':info(b),'source_roles':outline_json(sa),'target_roles':outline_json(ta),'selected_prefix_alignment_source_only':info(aa),'selected_prefix_capture_events':events,'meaning':SEM[k],'status':'missing exact complete native export in inspected current-input-P family'})
# Validate prior accepted exports as exact syntax; no parent replay or new proof acceptance.
known=[]
for k,name,pin,rev,rpin in [(4,'native-canonical-u-input-p-gamma4-certificate.json','9f1e038471049611cdb77e489acbd4bc638c63f34c107581a6e821c5fd9ba09b','canonical-input-p-gamma4-independent-review.txt','4e0783a97c835f6ee1496e16b98276f22a9f3c49e38f9d1901502b6c6851156c'),(5,'native-canonical-u-input-p-gamma5-complete-linked-certificate.json','eaffb80b79305c73f258a934ef57058eff95deaddf69b4e86d8d46f9c9f3261d','canonical-input-p-gamma5-complete-independent-review.txt','c5e5d66183bd05f2324bdaaf82c09e04504059d0e4c32fcf76768b8ba1554dfa')]:
 c=load(H/name,pin);im=importer(c)
 if 'templates'in c:
  root=next(v for v in c['templates']if v['name']==c['roots'][0]);out=im(root['output']);export=root['name']
 else:out=im(c['output']);export='linked output'
 assert out==I(cs[k],ts[k]);rp=M/rev;rr=rp.read_bytes();assert hashlib.sha256(rr).hexdigest()==rpin
 q={'certificate':str((H/name).relative_to(W)).replace('\\','/'),'sha256':pin,'export':export,'review':str(rp.relative_to(W)).replace('\\','/'),'review_sha256':rpin,'exact_endpoint_matches':True,'native_replay_this_intake':False}
 rows[k]['status']='independently accepted exact complete native arrow';rows[k]['available_proof']=q;known.append(q)
well=load(H/'native-canonical-u-input-p-gamma5-well-certificate.json','efc3fc85bab02ec7bebf994323d16122f2e8fc50ac7f418cedf74dff7b7daeca');wi=importer(well)
w0=wi(well['definitions']['RetainedCanonicalWell']);w1=wi(well['definitions']['TargetIntermediateWell'])
reuse=[]
for k in(0,1):
 ao,ta=outline(aligned[k],KINDS[k]),outline(ts[k],KINDS[k]);reuse.append({'clause':k,'output_well_exact_matches_gamma5':ao['output_well']==w0 and ta['output_well']==w1,'input_well_needed':{'antecedent':info(ta['parameters'][0]['well']),'consequent':info(ao['parameters'][0]['well'])},'filter_needed':{'antecedent':info(ao['filter']),'consequent':info(ta['filter'])},'member_alpha':list(zip(ao['members'],ta['members'])),'selected_prefix_output':info(aligned[k])})
assert reuse[0]['input_well_needed']==reuse[1]['input_well_needed']
# Source-only recursive alpha comparison. This is an inventory, never an inference rule.
def alpha_inventory(a,b):
 seen=set();changes=[];captures=[]
 def go(v,w,path=()):
  if v==w or (v,w)in seen:return
  seen.add((v,w));aa,bb=t[v],t[w];assert aa[0]==bb[0],(path,aa,bb)
  if aa[0]=='Q':
   z,y=t[aa[1]][1],t[bb[1]][1];body=aa[2]
   if z!=y:
    start=len(EV);body=sub(body,z,y);captures.extend(EV[start:]);changes.append({'path':path,'from':z,'to':y,'body_before_hash':sh(aa[2]),'body_after_hash':sh(body)})
   go(body,bb[2],path+(2,))
  elif aa[0]=='I':go(aa[1],bb[1],path+(1,));go(aa[2],bb[2],path+(2,))
  else:assert aa==bb,(path,aa,bb)
 go(a,b);return {'source_only_alpha_equivalent':True,'distinct_changed_binder_pairs':len(changes),'changes':changes,'observed_capture_events':captures,'logical_proof_claim':False}
for k in range(11):
 EV.clear();rows[k]['full_source_only_alpha_inventory']=alpha_inventory(cs[k],ts[k])
EV.clear();parameter_well_inventory=alpha_inventory(reuse[0]['input_well_needed']['antecedent']['node'],reuse[0]['input_well_needed']['consequent']['node'])
# Both source and target relations for all eleven clauses remain within the same free-coordinate interface.
ops=[]
for p,pin in [(QM/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),(K/'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'),(H/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')]:
 c=load(p,pin);ops.append({'path':str(p.relative_to(W)).replace('\\','/'),'sha256':pin,'templates':len(c['templates']),'exports':[v['name']for v in c['templates']if v['name']in('domainProbe2ToFresh','domainFreshToProbe2','composition','k','nativeS','distribution','exchange','nativeSpecializationQuantifiedInputs','nativeAlphaLiftQuantifiedInputs','gamma0ImplicationCongruence','gamma0Identity')],'replayed':False})
source_inventory=[p.name for p in sorted(H.glob('native-canonical-u-input-p-*-certificate.json'))]
MAN={'format':'canonical-input-p-p0-source-intake-v1','claim':'Source and exact-export inventory only. No new proof, replay, full P0/P/U/X0 or kernel claim.','inputs':inputs,'source_path':{'full_C1_root':9457,'to_literal_U9325_ast_child_path':c1path,'canonical_U':9325,'current_U_definition':'OutputWholeU','canonical_inputP':8084,'current_inputP_field_intake':d['definitions']['old_fields'][3],'canonical_P_binders':pp[:2],'current_P_binders':op[:2]},'full_common_intake':{'source_P0':info(pp[-1]),'free_substitution':[31,26],'common_P0':info(COMMON),'capture_events':COMMON_EVENTS,'support_substitution':[32,27],'support_substitution_is_identity':True,'support_capture_events':SUPPORT_EVENTS,'target_P0':info(op[-1]),'association':'right-associated eleven conjunctions; ten successive decoded AND-lefts and final remainder'},'clauses':rows,'confirmed_complete_indices':[4,5],'unproved_complete_indices':[0,1,2,3,6,7,8,9,10],'existing_current_family_files':source_inventory,'next_candidate':{'indices':[0,1],'next_minimal_field':'shared contravariant input parameter Well at row28/support29','exact_next_field_source_positions':{'target_intermediate_raw_Well':542,'canonical_raw_Well':5288,'canonical_clause_source':7146,'canonical_Well_selected_parameter_reconstruction':[[33,28],[34,29]],'free_labels':[1,28,29]},'field_interfaces':reuse,'parameter_well_source_only_alpha_inventory':parameter_well_inventory,'planned_order':['one exact input-Well arrow','paid outer parameter33/34 and witness35/36 to28/29 and30/31','domain arrows under exact generic guards','paid member37/38 to32/33 plus positive/negative App comparison','compose one complete Gamma0, then reuse the exact proved fields for Gamma1 if within the same per-packet caps'],'no_pair_size_estimate':'No native generation was run. A complete pair is not asserted to fit3MiB/50k.'},'available_operations':ops,'terms':t,'elapsed_source_analysis_seconds':time.monotonic()-START,'limits':{'input_bytes_lt':3*1048576,'terms_lt':50000,'local_seconds_total_limit':25,'native_replay_performed':False}}
assert time.monotonic()-START<15 and len(t)<50000
out=H/'canonical-input-p-p0-source-intake.json';raw=(json.dumps(MAN,sort_keys=True,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576;out.write_bytes(raw)
print(json.dumps({'manifest':out.name,'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(t),'captures':COMMON_EVENTS,'confirmed':[4,5],'missing':MAN['unproved_complete_indices'],'next_reuse':reuse,'clauses':[{ 'i':z['index'],'from':z['source_position']['original_conjunct'],'to':z['target_position']['conjunct'],'srcparams':[(p['row_or_object'],p.get('support'))for p in z['source_roles']['parameters']],'dstparams':[(p['row_or_object'],p.get('support'))for p in z['target_roles']['parameters']],'srcout':[z['source_roles']['output_row'],z['source_roles']['output_support']],'dstout':[z['target_roles']['output_row'],z['target_roles']['output_support']],'srcmembers':z['source_roles']['members'],'dstmembers':z['target_roles']['members'],'captures':z['selected_prefix_capture_events']}for z in rows],'seconds':time.monotonic()-START},indent=2))
