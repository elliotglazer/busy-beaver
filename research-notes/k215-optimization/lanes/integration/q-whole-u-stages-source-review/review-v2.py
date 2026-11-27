"""Independent whole-U field/split source audit; no proof replay."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2];OUT=HERE/'review-v2.json';assert not OUT.exists()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();report={'utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(Path(__file__))}
def budget():assert time.monotonic()-START<24

def run():
 src=W/'lanes/integration/q-canonical-output-p-intake/intake.py';assert sha(src)=='309b3cc393188cd2d3c43863f15312f134a8996010a79871dff97ec7412dff2f'
 setup=[]
 for st in ast.parse(src.read_text(encoding='utf-8-sig')).body:
  if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='npool'for t in st.targets):break
  setup.append(st)
 s={'__file__':str(src)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(src),'exec'),s)
 ts=s['ts'];mk=s['mk'];num=s['num'];I=s['I'];Q=s['Q'];F=s['F'];R=s['R'];pair=s['pair'];both=s['both'];free=s['free'];reader=s['reader'];cx=s['cx'];cf=s['cf'];rd=s['TraceRead']();N=s['N'];AND=s['BOTH']
 ED=lambda v,d,b:N(Q(v,N(AND(d,b))))
 inventory={};docs={};reads={}
 def load(key,path,pin):
  budget();raw=path.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
  c=json.loads(raw);assert len(c.get('terms',[]))<50000;docs[key]=c
  if 'terms'in c:reads[key]=reader(c)
  inventory[key]={'path':str(path.relative_to(W)).replace('\\','/'),'sha256':pin,'bytes':len(raw),'terms':len(c.get('terms',[]))};return c
 d=W/'lanes/integration/q-whole-u-source-intake';assert sha(d/'intake.py')=='959591a58a788e4bf472c0186b9b028cff6ee07866657f83d008f1691cd9442f'
 packet=load('packet',d/'whole-u-intake.json','073b833410a8c00011cf241d7728bb6e12717a158f726bd86a2df10032349c5a');pk=reads['packet']
 fixed={
 'raw':('lanes/k-schema/viable-alternative/x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'),
 'alpha4':('lanes/equality-seed/full-q-n-calculus/native-canonical-u-existsupport4097-to32-linked-certificate.json','ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7'),
 'domains':('lanes/equality-seed/full-q-n-calculus/native-canonical-u-four-domain-arrows-certificate.json','d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148'),
 'input_well':('lanes/equality-seed/full-q-n-calculus/native-canonical-u-input-well-certificate.json','1c9861026fb101409b8c9e9c2e54283ffed4b1f58f870a4d0eb561307d0ae067'),
 'output_well':('lanes/equality-seed/full-q-n-calculus/native-canonical-u-output-well-certificate.json','eb2603618c3806800f14441f0e35c79081c39ae4d1be3daec0e8409704bc29cb'),
 'union':('lanes/equality-seed/full-q-n-calculus/native-canonical-u-union-certificate.json','4f2242beb17eeee313600b7d87a9b8e4ea057bad766a9efe2db96d7ba418c1d7'),
 'input_p':('lanes/integration/q-input-p-guard-assembly/native-canonical-input-p-complete-linked-certificate.json','af7c414e41f1e9b48043308e6156099146c258b82e94dbf0e6d029b7245b0c41'),
 'output_p':('lanes/integration/q-output-p-complete/native-canonical-output-p-complete-linked-certificate.json','37c36dabfbbfeec351dd5f11a6cf00290e44c1c79ef5ccccf68fa6e23d196097'),
 'specialization':('lanes/equality-seed/full-q-n-calculus/native-whole-c2-u-specialization22-to27-linked-certificate.json','aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6'),
 'alpha1':('lanes/equality-seed/full-q-n-calculus/native-canonical-u-outer24-to29-linked-certificate.json','1fcfc2ada557f5d56bec1204ce456082670a190e44a27f5f0119ec37d6952591'),
 'alpha2':('lanes/equality-seed/full-q-n-calculus/native-canonical-u-support25-to30-linked-certificate.json','a653e27d06afca389297f96bb0c46c82e137c77011590fc69530612f8c4a0b39'),
 'alpha3':('lanes/equality-seed/full-q-n-calculus/native-canonical-u-exist26-to31-linked-certificate.json','234f572a69a89c2bd389bbc6c64834cfdd6dfbc5119cb3b8098a46778118a1f5')}
 assert set(packet['inputs'])==set(fixed)
 for key,(path,pin)in fixed.items():
  c=load(key,W/path,pin);assert packet['inputs'][key]=={**inventory[key],'format':c['format']}
 C1=cx(9457);CU=cx(9325);IU=s['g']['source_u'];assert IU==reads['alpha4'](docs['alpha4']['definitions']['OutputWholeU'])
 assert reads['alpha4'](docs['alpha4']['output'])==I(reads['alpha4'](docs['alpha4']['definitions']['InputWholeU']),IU)
 def cp(j,path):a,b=pair(j);return(a,path+[1]),(b,path+[2])
 def cn(j,path):a,b=cp(j,path);assert b[0]==F;return a
 def ca(j,path):a,b=cp(*cn(j,path));return a,cn(*b)
 def forall(j,path,v):
  vv,b=s['qr'](j);assert vv==v;return cp(b,path+[2])
 def exists(j,path,v):
  j,path=cn(j,path);vv,b=s['qr'](j);assert vv==v;return ca(*cn(b,path+[2]))
 def fields(j):
  a,c=forall(j,[],29);b,c=forall(*c,30);w,c=cp(*c);p,c=cp(*c);d,c=exists(*c,31);e,c=exists(*c,32);wo,c=ca(*c);po,u=ca(*c);return[a,b,w,p,d,e,wo,po,u]
 cc,ic=fields(CU),fields(IU);C=[j for j,path in cc];A=[j for j,path in ic]
 CIDS=[723,728,3209,8084,1006,1011,4246,9292,9301];IIDS=[6,12,172,1842,1845,1848,1863,2923,2951]
 assert C==[cx(j)for j in CIDS]and A==[cf(j)for j in IIDS]
 assert C==list(s['g']['raw_canonical_fields'])and A==list(s['g']['raw_intermediate_fields'])
 def output(a):return ED(31,a[4],ED(32,a[5],AND(a[6],AND(a[7],a[8]))))
 def matrix(a):return I(a[2],I(a[3],output(a)))
 def wrap(a):return Q(29,I(a[0],Q(30,I(a[1],matrix(a)))))
 H=C[:4]+A[4:];HU=wrap(H)
 assert wrap(C)==CU and wrap(A)==IU and [j for j,p in fields(HU)]==H
 assert free(CU)==free(IU)==free(HU)=={1,27}
 assert output(A)==output(H)and A[4:]==H[4:]and C[:4]==H[:4]
 def trace(j,path):
  pol=1;bind=[]
  for side in path:
   t=ts[j];assert t[0]in('I','Q')and side in(1,2)
   if t[0]=='Q':assert side==2;bind.append(ts[t[1]][1])
   elif side==1:pol=-pol
   j=t[side]
  return j,pol,bind
 c1path=s['g']['path'];node,c1pol,c1bind=trace(C1,c1path);assert node==CU and c1pol==1 and 27 in c1bind
 POL=[-1]*4+[1]*5;FREE=[{1,29},{1,30},{1,29,30},{1,29},{1,31},{1,32},{1,31,32},{1,31},{1,27,29,31}]
 for i in range(9):
  for whole,(j,path)in[(CU,cc[i]),(IU,ic[i]),(HU,fields(HU)[i])]:assert trace(whole,path)[:2]==(j,POL[i])
  assert free(C[i])==free(A[i])==FREE[i]
 for i,r,old,new in[(0,29,25,30),(1,30,26,31),(4,31,27,32),(5,32,28,33)]:assert(A[i],C[i])==(s['DOM'](r,old),s['DOM'](r,new))
 for a in(A,C):
  rd.well(a[2],29,30);rd.well(a[6],31,32)
  x,b=rd.alld(a[8]);y,b=rd.alld(b);out,body=rd.iff(b);left,right=pair(body)
  rd.app(out,31,x,y);rd.app(rd.neg(left),27,x,y);rd.app(right,29,x,y)
 # Full input/output P and all22 P0 clauses were parsed by the independent source prefix.
 SPECS=[('input_row','domains','input_row29'),('input_support','domains','input_support30'),('input_well','input_well','canonicalC1InputWellToIntermediateUInputWell'),('input_p','input_p','canonicalInputPToIntermediate'),('output_row','domains','output_row31'),('output_support','domains','output_support32'),('output_well','output_well','intermediateUOutputWellToCanonicalC1OutputWell'),('output_p','output_p','intermediateOutputPToCanonical'),('union','union','intermediateUUnionToCanonicalC1Union')]
 def declared(key,name):
  d=docs[key];get=reads[key]
  if 'templates'in d:
   z=next(z for z in d['templates']if z['name']==name);assert name in d['roots']and not z['parameters']and not z['guards']
  elif 'proofs'in d:z=next(z for z in d['proofs']if z['name']==name)
  else:assert d['export']==name;z=d
  assert z['proof'][z['endpoint']]['formula']==z['output'];return get(z['output'])
 req=[]
 for i,(role,key,name)in enumerate(SPECS):
  arrow=I(C[i],A[i])if i<4 else I(A[i],C[i]);assert declared(key,name)==arrow
  req.append({'role':role,'field_index':i,'canonical_raw_id':CIDS[i],'intermediate_four_domain_id':IIDS[i],'direction':'canonical to intermediate'if i<4 else'intermediate to canonical','polarity':POL[i],'canonical_path':cc[i][1],'intermediate_path':ic[i][1],'supplier':key,'supplier_path':fixed[key][0],'supplier_sha256':fixed[key][1],'export':name,'required_formula':arrow,'free_labels':sorted(FREE[i])})
 payloadA=AND(A[6],AND(A[7],A[8]));payloadC=AND(C[6],AND(C[7],C[8]))
 expected={'CanonicalC1_9457':C1,'CanonicalU9325':CU,'IntermediateU':IU,'OldOutputPayload':payloadA,'CanonicalOutputPayload':payloadC,'OldExistentialOutput':output(A),'CanonicalExistentialOutput':output(C),'OldInputMatrix':matrix(A),'CanonicalInputMatrix':matrix(C),'PayloadArrowRequired':I(payloadA,payloadC),'OutputArrowRequired':I(output(A),output(C)),'InputMatrixArrowRequired':I(matrix(A),matrix(C)),'WholeUArrowRequired':I(IU,CU)}
 # Auxiliary C2 specialization is checked as an interface, not as a proved premise.
 captures=[]
 @lru_cache(None)
 def labels(j):
  t=ts[j]
  if t[0]=='NUM':return frozenset()
  if t[0]in('R','E'):return free(j)
  if t[0]=='I':return labels(t[1])|labels(t[2])
  return labels(t[2])|{ts[t[1]][1]}
 @lru_cache(None)
 def capture_sub(j,x,y):
  if x not in free(j):return j
  t=ts[j]
  if t[0]in('R','E'):return mk(t[0],*[num(y if ts[v][1]==x else ts[v][1])for v in t[1:]])
  if t[0]=='I':return I(capture_sub(t[1],x,y),capture_sub(t[2],x,y))
  z,b=s['qr'](j);assert z!=x
  if z==y:
   v=1+max(labels(b)|{x,y});captures.append([z,v,x,y]);b=capture_sub(b,z,v);z=v
  return Q(z,capture_sub(b,x,y))
 spec=docs['specialization'];sr=reads['specialization'];h=sr(spec['definitions']['ExactC2UImplication']);hp=sr(spec['definitions']['CaptureSafeFree27Instance'])
 assert pair(h)[1]==cx(13199)and free(h)=={1,22}and free(hp)=={1,27}and capture_sub(h,22,27)==hp
 assert sr(spec['output'])==I(Q(22,h),hp)
 before=pair(hp)[1];assert capture_sub(cx(13199),22,27)==before;original=before;chain=[]
 for n in range(1,5):
  key=f'alpha{n}';d=docs[key];get=reads[key]
  a=get(d['definitions']['OriginalSpecializedCanonicalU'if n==1 else'InputWholeU']);b=get(d['definitions']['Outer29IntermediateU'if n==1 else'OutputWholeU'])
  assert a==before and free(a)==free(b)=={1,27}and get(d['output'])==I(a,b)and d['proof'][d['endpoint']]['formula']==d['output'];before=b
  chain.append({'supplier':key,'path':fixed[key][0],'sha256':fixed[key][1],'format':d['format'],'before':a,'after':b,'required_formula':I(a,b)})
 assert before==IU
 expected.update(SpecializedCanonicalU=original,ExactC2UImplication=h,CaptureSafeFree27Instance=hp,FullCanonicalChainArrowRequired=I(original,CU))
 def check_packet(p):
  z=reader(p);assert p['status']=='SOURCE_ONLY_WHOLE_U_INTERFACES_MATCH'and p['native_replay_performed']is False and p['proved_whole_U']is False
  assert {k:z(j)for k,j in p['definitions'].items()}==expected
  assert p['canonical_C1_to_U_path']==c1path and p['canonical_C1_U_polarity']==c1pol and p['canonical_C1_enclosing_binders']==c1bind
  assert len(p['required_field_arrows'])==9
  for got,want in zip(p['required_field_arrows'],req):
   got=dict(got);got['required_formula']=z(got['required_formula']);assert got==want
  assert len(p['upstream_alpha_chain'])==4
  for got,want in zip(p['upstream_alpha_chain'],chain):
   got=dict(got)
   for key in('before','after','required_formula'):got[key]=z(got[key])
   assert got==want
  assert not p['missing_field_supplier_interfaces']
 check_packet(packet)
 defs={**expected,'HybridU':HU,'InputStageRequired':I(IU,HU),'OutputStageRequired':I(HU,CU),'HybridInputMatrix':matrix(H),'HybridExistentialOutput':output(H)}
 for i in range(9):defs[f'CanonicalField{i}']=C[i];defs[f'IntermediateField{i}']=A[i];defs[f'HybridField{i}']=H[i];defs[f'FieldArrow{i}']=req[i]['required_formula']
 outterms=[];memo={}
 def put(j):
  if j in memo:return memo[j]
  t=ts[j];a=list(t)if t[0]=='NUM'else[t[0],put(t[1]),put(t[2])];memo[j]=len(outterms);outterms.append(a);return memo[j]
 df={k:put(j)for k,j in defs.items()}
 manifest={'status':'INDEPENDENT_SOURCE_ONLY_STAGE_PLAN_NOT_PROOF','source_intake_sha256':inventory['packet']['sha256'],'reviewer_sha256':sha(Path(__file__)),'definitions':df,'terms':outterms,'field_roles':[r[0]for r in SPECS],'field_polarities':POL,'input_stage_changes':[0,1,2,3],'output_stage_changes':[4,5,6,7,8],'shared_universal_binders':[29,30],'shared_existential_witnesses':[31,32],'free_labels':[1,27],'main_split_substitution_capture_events':[],'upstream_specialization_capture_events':captures,'field_suppliers':[{k:v for k,v in row.items()if k!='required_formula'}for row in req],'scope':'Source/interface audit only. Main split is immediate intermediateU -> HybridU -> canonicalU9325. No native replay or proof claim; upstream specialization H antecedent justification remains outside this source split.'}
 negative=[]
 def reject(label,fn):
  budget()
  try:fn()
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
  else:raise AssertionError('corruption accepted: '+label)
 def bad_packet(edit):p=copy.deepcopy(packet);edit(p);check_packet(p)
 for i in range(9):
  def reverse(p,i=i):
   r=p['required_field_arrows'][i];t=p['terms'][r['required_formula']];p['terms'].append(['I',t[2],t[1]]);r['required_formula']=len(p['terms'])-1
  reject(f'reversed field{i} arrow',lambda i=i:bad_packet(lambda p:reverse(p,i)))
 reject('omitted output union field',lambda:bad_packet(lambda p:p['required_field_arrows'].pop()))
 reject('source-only packet marked proved',lambda:bad_packet(lambda p:p.__setitem__('proved_whole_U',True)))
 def validate_split(h,input_arrow,output_arrow):
  assert h==wrap(C[:4]+A[4:])and input_arrow==I(IU,h)and output_arrow==I(h,CU)
  assert [j for j,p in fields(h)][:4]==C[:4]and[j for j,p in fields(h)][4:]==A[4:]
 validate_split(HU,I(IU,HU),I(HU,CU))
 reject('input stage prematurely changes output P',lambda:validate_split(wrap(C[:4]+A[4:7]+[C[7]]+A[8:]),I(IU,HU),I(HU,CU)))
 reject('input stage reversed',lambda:validate_split(HU,I(HU,IU),I(HU,CU)))
 reject('output stage reversed',lambda:validate_split(HU,I(IU,HU),I(CU,HU)))
 reject('output witnesses removed',lambda:validate_split(matrix(H),I(IU,matrix(H)),I(matrix(H),CU)))
 raw=(json.dumps(manifest,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(outterms)<50000
 with(HERE/'stage-source-manifest.json').open('xb')as f:f.write(raw)
 # Current acceptance is a status correction, not a premise of this source audit.
 acceptance=W/'review/q-output-p-complete-accepted-20261119.json';assert sha(acceptance)=='f078dcfbb1d297db27d7ad4cc5f1bfafe760c74575453f3de63becf15352f511'
 budget()
 report.update(status='INDEPENDENT_WHOLE_U_NINE_FIELDS_AND_SPLIT_SOURCE_PASS',source_prefix_sha256=sha(src),intake_script_sha256='959591a58a788e4bf472c0186b9b028cff6ee07866657f83d008f1691cd9442f',intake_packet_sha256=inventory['packet']['sha256'],manifest_sha256=hashlib.sha256(raw).hexdigest(),manifest_terms=len(outterms),manifest_bytes=len(raw),checked_packet_definitions=len(expected),field_count=9,field_polarities=POL,field_export_interfaces=9,shared_universals=[29,30],shared_existentials=[31,32],free_labels=[1,27],stage_capture_events=[],upstream_specialization_capture_events=captures,negative_controls=negative,inputs=inventory,stale_metadata=['Packet remaining_work still requests independent output-P review; root accepted it in f078dcfbb1d297db27d7ad4cc5f1bfafe760c74575453f3de63becf15352f511.'],native_replay_performed=False,prior_attempt={'reviewer_sha256':sha(HERE/'review.py'),'receipt_sha256':sha(HERE/'review.json'),'result':'Failed independent union-role assumption; corrected from raw App row atoms31,27,29; intake unchanged.'},union_grammar='App(31,x,y) iff (App(27,x,y) OR App(29,x,y))',elapsed_seconds=time.monotonic()-START,scope=manifest['scope'])
try:run()
except Exception as e:report.update(status='BOUNDED_SOURCE_REVIEW_FAILED_NOT_ACCEPTED',error=repr(e),traceback=traceback.format_exc(limit=7),elapsed_seconds=time.monotonic()-START)
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with OUT.open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k!='inputs'},indent=2))
