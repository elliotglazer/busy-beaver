"""Source-only whole-U intake. No producer helper import or native proof replay."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import copy,hashlib,json,time
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
E='lanes/equality-seed/full-q-n-calculus/';K='lanes/k-schema/viable-alternative/'
FILES={
 'raw':(K+'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'),
 'specialization':(E+'native-whole-c2-u-specialization22-to27-linked-certificate.json','aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6'),
 'alpha1':(E+'native-canonical-u-outer24-to29-linked-certificate.json','1fcfc2ada557f5d56bec1204ce456082670a190e44a27f5f0119ec37d6952591'),
 'alpha2':(E+'native-canonical-u-support25-to30-linked-certificate.json','a653e27d06afca389297f96bb0c46c82e137c77011590fc69530612f8c4a0b39'),
 'alpha3':(E+'native-canonical-u-exist26-to31-linked-certificate.json','234f572a69a89c2bd389bbc6c64834cfdd6dfbc5119cb3b8098a46778118a1f5'),
 'alpha4':(E+'native-canonical-u-existsupport4097-to32-linked-certificate.json','ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7'),
 'domains':(E+'native-canonical-u-four-domain-arrows-certificate.json','d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148'),
 'input_well':(E+'native-canonical-u-input-well-certificate.json','1c9861026fb101409b8c9e9c2e54283ffed4b1f58f870a4d0eb561307d0ae067'),
 'output_well':(E+'native-canonical-u-output-well-certificate.json','eb2603618c3806800f14441f0e35c79081c39ae4d1be3daec0e8409704bc29cb'),
 'union':(E+'native-canonical-u-union-certificate.json','4f2242beb17eeee313600b7d87a9b8e4ea057bad766a9efe2db96d7ba418c1d7'),
 'input_p':('lanes/integration/q-input-p-guard-assembly/native-canonical-input-p-complete-linked-certificate.json','af7c414e41f1e9b48043308e6156099146c258b82e94dbf0e6d029b7245b0c41'),
 'output_p':('lanes/integration/q-output-p-complete/native-canonical-output-p-complete-linked-certificate.json','37c36dabfbbfeec351dd5f11a6cf00290e44c1c79ef5ccccf68fa6e23d196097')}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
DOCS={};INPUTS={}
for k,(name,pin) in FILES.items():
 p=W/name;b=p.read_bytes();assert len(b)<3*1048576 and hashlib.sha256(b).hexdigest()==pin
 c=json.loads(b);assert len(c['terms'])<50000
 DOCS[k]=c;INPUTS[k]={'path':name,'sha256':pin,'bytes':len(b),'terms':len(c['terms']),'format':c['format']}
terms=[];pool={}
def mk(*a):
 assert time.monotonic()-START<20
 if a not in pool:assert len(terms)<50000;pool[a]=len(terms);terms.append(list(a))
 return pool[a]
N=lambda n:mk('NUM',n);I=lambda a,b:mk('I',a,b);Q=lambda z,b:mk('Q',N(z),b);R=lambda a,b:mk('R',N(a),N(b));F=N(1)
NEG=lambda a:I(a,F);AND=lambda a,b:NEG(I(a,NEG(b)));EX=lambda z,a:NEG(Q(z,NEG(a)));D=lambda r,p:Q(p,I(R(1,p),R(r,p)))
def importer(c):
 @lru_cache(None)
 def get(j):
  assert type(j)is int and 0<=j<len(c['terms']);a=c['terms'][j]
  if a[0]=='NUM':assert len(a)==2 and type(a[1])is int and a[1]>=0;return N(a[1])
  assert a[0]in('I','Q','R','E')and len(a)==3 and all(type(v)is int and 0<=v<j for v in a[1:]);return mk(a[0],get(a[1]),get(a[2]))
 return get
READ={k:importer(c)for k,c in DOCS.items()}
def get(k,j):return READ[k](j)
def definition(k,n):return get(k,DOCS[k]['definitions'][n])
def imp(j):assert terms[j][0]=='I';return terms[j][1:]
def both(j):a,f=imp(j);assert f==F;a,b=imp(a);b,f=imp(b);assert f==F;return a,b
@lru_cache(None)
def free(j):
 a=terms[j]
 if a[0]=='NUM':assert j==F;return frozenset()
 if a[0]in('R','E'):return frozenset(terms[x][1]for x in a[1:])
 if a[0]=='I':return free(a[1])|free(a[2])
 assert a[0]=='Q';return free(a[2])-{terms[a[1]][1]}
@lru_cache(None)
def labels(j):
 a=terms[j]
 if a[0]=='NUM':return frozenset()
 if a[0]in('R','E'):return free(j)
 if a[0]=='I':return labels(a[1])|labels(a[2])
 return labels(a[2])|{terms[a[1]][1]}
captures=[]
@lru_cache(None)
def sub(j,x,y):
 if x not in free(j):return j
 a=terms[j]
 if a[0]in('R','E'):return mk(a[0],*[N(y if terms[v][1]==x else terms[v][1])for v in a[1:]])
 if a[0]=='I':return I(sub(a[1],x,y),sub(a[2],x,y))
 assert a[0]=='Q';v=terms[a[1]][1];b=a[2];assert v!=x
 if v==y:
  fresh=1+max(labels(b)|{x,y});captures.append([v,fresh,x,y]);b=sub(b,v,fresh);v=fresh
 return Q(v,sub(b,x,y))
def cimp(c):j,p=c;a,b=imp(j);return(a,p+[1]),(b,p+[2])
def cneg(c):a,b=cimp(c);assert b[0]==F;return a
def cboth(c):a,b=cimp(cneg(c));return a,cneg(b)
def callD(c,z):
 j,p=c;a=terms[j];assert a[0]=='Q'and terms[a[1]]==['NUM',z];return cimp((a[2],p+[2]))
def cexD(c,z):
 j,p=cneg(c);a=terms[j];assert a[0]=='Q'and terms[a[1]]==['NUM',z];return cboth(cneg((a[2],p+[2])))
def fields(j):
 dr,c=callD((j,[]),29);ds,c=callD(c,30);ws,c=cimp(c);ps,c=cimp(c);dt,c=cexD(c,31);du,c=cexD(c,32);wt,c=cboth(c);pt,un=cboth(c);return[dr,ds,ws,ps,dt,du,wt,pt,un]
def wrap(a):
 dr,ds,ws,ps,dt,du,wt,pt,un=a
 payload=AND(wt,AND(pt,un));outputs=EX(31,AND(dt,EX(32,AND(du,payload))))
 return Q(29,I(dr,Q(30,I(ds,I(ws,I(ps,outputs))))))
def atpath(root,path):
 cur=root;pol=1;bind=[]
 for side in path:
  a=terms[cur];assert a[0]in('I','Q')and side in(1,2)
  if a[0]=='Q':assert side==2;bind.append(terms[a[1]][1])
  elif side==1:pol=-pol
  cur=a[side]
 return cur,pol,bind
raw=DOCS['raw'];assert raw['roots']['X0Composition_X17']==9457
C1=get('raw',9457);CU=get('raw',9325);OU=definition('alpha4','OutputWholeU')
new_cur=fields(CU);old_cur=fields(OU);new=[j for j,p in new_cur];old=[j for j,p in old_cur]
CANON=[723,728,3209,8084,1006,1011,4246,9292,9301];MID=[6,12,172,1842,1845,1848,1863,2923,2951]
assert new==[get('raw',j)for j in CANON]and old==[get('domains',j)for j in MID]
assert old==[get('domains',j)for j in DOCS['domains']['definitions']['old_fields']]
assert new==[get('domains',j)for j in DOCS['domains']['definitions']['canonical_fields']]
assert OU==definition('domains','AlignedIntermediateU')and CU==definition('domains','CanonicalC1U9325')
assert wrap(old)==OU and wrap(new)==CU and free(OU)==free(CU)=={1,27}
@lru_cache(None)
def find_paths(j,wanted):
 if j==wanted:return ((),)
 a=terms[j]
 if a[0]in('NUM','R','E'):return ()
 return tuple((side,)+p for side in ([2]if a[0]=='Q'else[1,2])for p in find_paths(a[side],wanted))
paths=find_paths(C1,CU);assert len(paths)==1;C1PATH=list(paths[0]);_,c1pol,c1bind=atpath(C1,C1PATH);assert c1pol==1 and 27 in c1bind
POL=[-1,-1,-1,-1,1,1,1,1,1]
for i in range(9):
 for root,c in [(CU,new_cur[i]),(OU,old_cur[i])]:assert atpath(root,c[1])[:2]==(c[0],POL[i])
for i,row,op,np in [(0,29,25,30),(1,30,26,31),(4,31,27,32),(5,32,28,33)]:assert(old[i],new[i])==(D(row,op),D(row,np))
EXPECTED_FREE=[{1,29},{1,30},{1,29,30},{1,29},{1,31},{1,32},{1,31,32},{1,31},{1,27,29,31}]
assert all(free(old[i])==free(new[i])==EXPECTED_FREE[i]for i in range(9))
# Match complete concrete supplier exports. This checks source interfaces only.
def export_formula(key,name):
 c=DOCS[key]
 if 'templates'in c:
  t=next(t for t in c['templates']if t['name']==name);assert name in c['roots']and not t['parameters']and not t['guards'];assert t['proof'][t['endpoint']]['formula']==t['output'];j=t['output']
 elif 'proofs'in c:
  t=next(t for t in c['proofs']if t['name']==name);assert t['proof'][t['endpoint']]['formula']==t['output'];j=t['output']
 else:
  assert c.get('export')==name;assert c['proof'][c['endpoint']]['formula']==c['output'];j=c['output']
 return get(key,j)
SPECS=[('input_row','domains','input_row29'),('input_support','domains','input_support30'),('input_well','input_well','canonicalC1InputWellToIntermediateUInputWell'),('input_p','input_p','canonicalInputPToIntermediate'),('output_row','domains','output_row31'),('output_support','domains','output_support32'),('output_well','output_well','intermediateUOutputWellToCanonicalC1OutputWell'),('output_p','output_p','intermediateOutputPToCanonical'),('union','union','intermediateUUnionToCanonicalC1Union')]
req=[]
for i,(role,key,name)in enumerate(SPECS):
 a,b=(new[i],old[i])if POL[i]<0 else(old[i],new[i]);v=I(a,b);assert export_formula(key,name)==v
 req.append({'role':role,'field_index':i,'canonical_raw_id':CANON[i],'intermediate_four_domain_id':MID[i],'direction':'canonical to intermediate'if POL[i]<0 else'intermediate to canonical','polarity':POL[i],'canonical_path':new_cur[i][1],'intermediate_path':old_cur[i][1],'supplier':key,'supplier_path':FILES[key][0],'supplier_sha256':FILES[key][1],'export':name,'required_formula':v,'free_labels':sorted(free(a))})
# The saved alpha arrows compose by literal endpoint identity, without alpha inference.
H=definition('specialization','ExactC2UImplication');HP=definition('specialization','CaptureSafeFree27Instance');assert imp(H)[1]==get('raw',13199)
assert free(H)=={1,22}and free(HP)=={1,27};assert sub(H,22,27)==HP
assert get('specialization',DOCS['specialization']['output'])==I(Q(22,H),HP)
ORIGINAL=imp(HP)[1];assert ORIGINAL==definition('alpha1','OriginalSpecializedCanonicalU')
chain=[];before=ORIGINAL
for n in range(1,5):
 key=f'alpha{n}';c=DOCS[key];a=definition(key,'OriginalSpecializedCanonicalU'if n==1 else'InputWholeU');b=definition(key,'Outer29IntermediateU'if n==1 else'OutputWholeU')
 assert before==a and get(key,c['output'])==I(a,b)and c['proof'][c['endpoint']]['formula']==c['output']
 assert free(a)==free(b)=={1,27};chain.append({'supplier':key,'path':FILES[key][0],'sha256':FILES[key][1],'format':c['format'],'before':a,'after':b,'required_formula':I(a,b)});before=b
assert before==OU
# Concrete planned intermediate stages. None is called a proved statement here.
payload_old=AND(old[6],AND(old[7],old[8]));payload_new=AND(new[6],AND(new[7],new[8]))
def exout(ds,payload):return EX(31,AND(ds[4],EX(32,AND(ds[5],payload))))
OUT_OLD=exout(old,payload_old);OUT_NEW=exout(new,payload_new)
STAGE_PAYLOAD=I(payload_old,payload_new);STAGE_OUTPUT=I(OUT_OLD,OUT_NEW)
MATRIX_OLD=I(old[2],I(old[3],OUT_OLD));MATRIX_NEW=I(new[2],I(new[3],OUT_NEW))
STAGE_MATRIX=I(MATRIX_OLD,MATRIX_NEW)
FULL=I(OU,CU);CHAIN_FULL=I(ORIGINAL,CU)
defs={'CanonicalC1_9457':C1,'CanonicalU9325':CU,'IntermediateU':OU,'SpecializedCanonicalU':ORIGINAL,'ExactC2UImplication':H,'CaptureSafeFree27Instance':HP,'OldOutputPayload':payload_old,'CanonicalOutputPayload':payload_new,'OldExistentialOutput':OUT_OLD,'CanonicalExistentialOutput':OUT_NEW,'OldInputMatrix':MATRIX_OLD,'CanonicalInputMatrix':MATRIX_NEW,'PayloadArrowRequired':STAGE_PAYLOAD,'OutputArrowRequired':STAGE_OUTPUT,'InputMatrixArrowRequired':STAGE_MATRIX,'WholeUArrowRequired':FULL,'FullCanonicalChainArrowRequired':CHAIN_FULL}
for key,name in [('input_well','IntermediateWholeU'),('output_well','IntermediateWholeU'),('union','IntermediateWholeU')]:assert definition(key,name)==OU and definition(key,'CanonicalC1U9325')==CU
# Review records are metadata, never premises and never replayed here.
reviewpaths={'input_well':'lanes/k-schema/viable-alternative/canonical-u-input-well-independent-check.json','output_well':'lanes/k-schema/viable-alternative/canonical-u-output-well-independent-check.json','union':'lanes/q-machine/viable-alternative/canonical-u-union-independent-check.json','domains':'lanes/logical-basis/bb195-metatheory/canonical-u-four-domain-arrows-independent-check.json','alpha4':'lanes/logical-basis/bb195-metatheory/canonical-u-existsupport4097-to32-independent-check.json','input_p':'review/q-input-p-complete-accepted-20261119.json'}
reviews={}
for key,name in reviewpaths.items():
 p=W/name;c=json.loads(p.read_bytes());reviews[key]={'path':name,'sha256':sha(p),'reported_status':c['status']}
 if 'certificate_sha256'in c:assert c['certificate_sha256']==FILES[key][1]
 if key=='input_p':assert any(s['sha256']==FILES[key][1]for s in c['certificates'])
packet={'status':'SOURCE_ONLY_WHOLE_U_INTERFACES_MATCH','native_replay_performed':False,'proved_whole_U':False,'inputs':INPUTS,'definitions':defs,'terms':copy.deepcopy(terms),'canonical_C1_to_U_path':C1PATH,'canonical_C1_U_polarity':c1pol,'canonical_C1_enclosing_binders':c1bind,'required_field_arrows':req,'upstream_alpha_chain':chain,'existing_review_metadata_only':reviews,'specialization_capture_events':captures,'missing_field_supplier_interfaces':[],'remaining_work':['Independently review complete output-P and its actual dependencies.','Replay and consume all nine exact field suppliers in a new native linked U proof.','Compose the output conjunctions, typed existentials31/32, input implication maps, domain guards and universal lifts30/29.','If the specialized-source endpoint is wanted, actually replay and compose the four saved alpha arrows with the new U arrow.'],'outside_scope':['Specialization of proved H requires its own actual parent replay and theorem consumption.','Old-side C1 comparison, surrounding C1/X0 assembly, theory calibration, literal machine and kernel claims are separate.']}
# Validate the serialized statement packet independently of generated indices.
def check(c):
 assert c['status']=='SOURCE_ONLY_WHOLE_U_INTERFACES_MATCH'and c['native_replay_performed']is False and c['proved_whole_U']is False
 assert c['inputs']==INPUTS and c['canonical_C1_to_U_path']==C1PATH and c['canonical_C1_U_polarity']==1
 assert len(c['terms'])<50000 and len({tuple(t)for t in c['terms']})==len(c['terms'])
 im=importer(c);assert{k:im(j)for k,j in c['definitions'].items()}==defs
 assert len(c['required_field_arrows'])==9
 for a,b in zip(c['required_field_arrows'],req):
  aa=dict(a);bb=dict(b);aa['required_formula']=im(aa['required_formula']);assert aa==bb
 assert len(c['upstream_alpha_chain'])==4
 for a,b in zip(c['upstream_alpha_chain'],chain):
  aa=dict(a)
  for k in ['before','after','required_formula']:aa[k]=im(aa[k])
  assert aa==b
 assert not c['missing_field_supplier_interfaces']
check(packet);negative=[]
def reject(name,fn):
 c=copy.deepcopy(packet);fn(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,StopIteration,ValueError,TypeError):negative.append(name)
 else:raise AssertionError(('corruption accepted',name))
def reversed_field(c,i):
 r=c['required_field_arrows'][i];t=c['terms'][r['required_formula']];q=['I',t[2],t[1]]
 if q not in c['terms']:c['terms'].append(q)
 r['required_formula']=c['terms'].index(q)
for i in range(9):reject('reversed '+req[i]['role'],lambda c,i=i:reversed_field(c,i))
reject('omitted union supplier',lambda c:c['required_field_arrows'].pop())
reject('input and output P supplier swapped',lambda c:c['required_field_arrows'][3].__setitem__('supplier_sha256',FILES['output_p'][1]))
reject('wrong source U',lambda c:c['definitions'].__setitem__('IntermediateU',c['definitions']['SpecializedCanonicalU']))
reject('unconditional U overclaim',lambda c:c['definitions'].__setitem__('WholeUArrowRequired',c['definitions']['CanonicalU9325']))
reject('missing shared output wrapper',lambda c:c['definitions'].__setitem__('CanonicalExistentialOutput',c['definitions']['CanonicalOutputPayload']))
reject('wrong C1 occurrence',lambda c:c['canonical_C1_to_U_path'].__setitem__(0,1))
reject('missing alpha stage',lambda c:c['upstream_alpha_chain'].pop(2))
reject('source report passed off as proof',lambda c:c.__setitem__('proved_whole_U',True))
packet['negative_controls']=negative;packet['elapsed_seconds']=time.monotonic()-START;packet['intake_script_sha256']=sha(Path(__file__))
assert packet['elapsed_seconds']<25
raw=(json.dumps(packet,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
with(HERE/'whole-u-intake.json').open('xb')as f:f.write(raw)
print(json.dumps({'status':packet['status'],'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(packet['terms']),'negative_controls':len(negative),'elapsed_seconds':packet['elapsed_seconds'],'C1_path':C1PATH,'C1_U_polarity':c1pol,'field_arrows':len(req),'missing_field_supplier_interfaces':[]}))