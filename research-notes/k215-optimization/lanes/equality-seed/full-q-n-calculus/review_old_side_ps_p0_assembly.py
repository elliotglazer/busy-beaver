"""Independent source recovery and finite replay for old-side PS P0 only."""
from pathlib import Path
from functools import lru_cache
import ast,copy,hashlib,json,time
SELF=Path(__file__).resolve();START=time.monotonic();E=SELF.parent
seed=E/'review_old_side_ps_gamma4.py'
assert hashlib.sha256(seed.read_bytes()).hexdigest()=='9b3407730ca8a9a6af85cce9d3f7a31e35307b39cc6fc723e678c02af1b3af57'
# Our previously independent SOURCE parser only. No producer is run.
__file__=str(seed)
exec(compile(seed.read_text().split('\nA=clauses(p02)[4]')[0],str(seed),'exec'),globals())
__file__=str(SELF)
CP='869a75a3c4820ca04196b380feb810a6deb37e98f4a99a01f441ba10d6c4f12e'
C=load(M/'native-old-side-ps-p0-forward-linked-certificate.json',CP)
assert hashlib.sha256((M/'native-old-side-ps-p0-forward-linked-proof.txt').read_bytes()).hexdigest()=='08fa0d94bb369b31fe0697d7ad27188237e9e2f4b487469ec0c8cc451a0e8bb5'
c2=load(K/'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad')
c2i=import_terms(c2);assert old2==sub(c2i(18676),22,27)
SRC=[297,329,396,436,478,555,621,695,841,924,1035]
DST=[6617,6649,6716,6756,6798,6875,6941,7015,7161,7244,7355]
S=clauses(p02);T=clauses(p01)
assert S==[si(j)for j in SRC]and T==[wi(j)for j in DST]
assert fv(p02)==fv(p01)=={1,17}
assert all(fv(j)=={1,17}for j in S+T)
def suffixes(j):
 r=[j]
 for _ in range(10):_,j=both(j);r.append(j)
 return r
SS=suffixes(p02);TT=suffixes(p01)
SPECS=[
 ([0,1],'0-1','b1464039f9323d799ab49c4c8666208637cc22106031981ac441fa07cde5a965'),
 ([2,3],'2-3','d5014cf3762816cb133eec0527d5289e1972e3923f4d2547e050f2f0ba1a6ede'),
 ([4],'4','517021c28fd5fad5d45842f35962d8982d4b797fe06ad86afd27955e7f33303d'),
 ([5],'5','48f720511d3295d5749e2d336c1ee6b0c65797b6f1519ed1a5cd27ae186e8514'),
 ([6,7],'6-7','fc9cb41c4201b8f685f9883c4cf35a492145546d7216873c68e39ab72877acd7'),
 ([8,9],'8-9','f7d6767006986ae460281f06d979bd9b303e6b79aba40fbcc8affb6aab802b5a'),
 ([10],'10','0128aac66776884f5377aca9c1b35d03872787367529889e6715df6a663fd3b9')]
PINS={}
for ids,label,h in SPECS:
 for k in ids:PINS['gamma'+str(k)]={'path':'lanes/logical-basis/bb195-metatheory/native-old-side-ps-gamma'+label+'-forward-certificate.json','certificate_sha256':h,'native_export':'oldSidePSGamma'+str(k)+'SpecializedC2ToC1'}
OP='6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a'
PINS['ops']={'path':'lanes/equality-seed/full-q-n-calculus/native-gamma0-congruence-operations-certificate.json','certificate_sha256':OP}
reader=M/'check-native-library-q218.py'
assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
ns={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),ns);replay=ns['ns']['replay']
libs={};native_checks=[]
for p in PINS.values():
 h=p['certificate_sha256']
 if h in libs:continue
 d=load(W/p['path'],h)
 assert d['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 done,sz,dp,count=replay(d);assert not count.get('CODE_ALIAS_R00',0)
 libs[h]=(d,done)
 native_checks.append({'path':p['path'],'sha256':h,'templates':len(done),'rows':sum(len(z['proof'])for z in d['templates'])})
 assert time.monotonic()-START<25

def instance(parent,name,args):
 d,proved=libs[parent];r=proved[name]
 assert len(args)==len(r['parameters'])and not r['guards']
 bd=dict(zip(r['parameters'],args))
 @lru_cache(None)
 def conv(k):
  if k in bd:return bd[k]
  a=d['terms'][k]
  if a[0]=='NUM':return node(*a)
  assert a[0]in('I','Q','R','E');return node(a[0],conv(a[1]),conv(a[2]))
 for a,b in r['disequalities']:
  aa,bb=t[conv(a)],t[conv(b)];assert aa[0]==bb[0]=='NUM'and aa[1]!=bb[1]
 return conv(r['output'])
checked=[]
for k in range(11):
 p=PINS['gamma'+str(k)];r=libs[p['certificate_sha256']][1][p['native_export']]
 assert r['parameters']==[]
 v=instance(p['certificate_sha256'],p['native_export'],[])
 assert v==I(S[k],T[k]);checked.append(v)
# Verify exact operator shapes independently of their prose names.
a,b,c0,d0=[R(v,v+100)for v in(201,202,203,204)]
assert instance(OP,'gamma0Identity',[a])==I(a,a)
assert instance(OP,'gamma0ImplicationCongruence',[a,b,c0,d0])==I(I(b,a),I(I(c0,d0),I(I(a,c0),I(b,d0))))
MAN='c7079206ea6e4a5f7e8b0ec226c11e6e1d208b1a234e9ce0c0baa209a65d6e40'
assert hashlib.sha256((M/'old-side-ps-assembly-input-manifest.json').read_bytes()).hexdigest()==MAN
# Review pins are status gates only. Nothing derives a formula from one.
assert len(C['independent_review_gates'])==7
for h,g in C['independent_review_gates'].items():
 assert h in libs and h!=OP
 assert hashlib.sha256((W/g['path']).read_bytes()).hexdigest()==g['sha256']

def check(z):
 assert z['format']=='old-side-ps-p0-eleven-conjunct-linked-v1'
 assert z['parent_pins']==PINS
 assert z['source_pins']=={'specialization':SP,'C1_witness':WP}
 assert z['source_terms']=={'source_PS':1071,'target_PS':7436,'source_P0':1065,'target_P0':7385}
 assert z['input_manifest_sha256']==MAN
 assert len(z['terms'])<50000
 for k,r in enumerate(z['terms']):
  assert isinstance(r,list)
  if r[0]=='NUM':assert len(r)==2 and type(r[1])is int and r[1]>=0
  else:assert len(r)==3 and r[0]in('I','Q','R','E')and all(type(j)is int and 0<=j<k for j in r[1:])
 iz=import_terms(z);dd=z['definitions']
 assert iz(dd['SourceP0'])==p02 and iz(dd['TargetP0'])==p01
 assert list(map(iz,dd['source_clauses']))==S and list(map(iz,dd['target_clauses']))==T
 out=[];imports=[];calls=0
 for j,r in enumerate(z['proof']):
  typ=r['rule']
  if typ=='IMPORT_CHECKED_GAMMA':
   k=r['index'];assert type(k)is int and 0<=k<11
   f=checked[k];imports.append(k)
  elif typ=='CALL':
   assert r['parent']=='ops'and r['export']in('gamma0Identity','gamma0ImplicationCongruence')
   f=instance(OP,r['export'],list(map(iz,r['args'])));calls+=1
  else:
   assert typ=='MP';p,q=r['args'];assert type(p)is type(q)is int and 0<=p<j and 0<=q<j
   antecedent,f=parts(out[p]);assert antecedent==out[q]
  assert f==iz(r['formula']);out.append(f)
 assert imports==list(range(11))and calls==31 and len(out)==102 and z['endpoint']==101
 assert iz(z['output'])==out[101]==I(p02,p01)
 assert len(z['conjunction_steps'])==10
 for k,row in zip(range(9,-1,-1),z['conjunction_steps']):
  assert row['index']==k and row['row']==20+9*(9-k)
  assert iz(row['source_suffix'])==SS[k]and iz(row['target_suffix'])==TT[k]
  assert out[row['row']]==I(SS[k],TT[k])
 return out
out=check(C);negative=[]
def reject(label,fn):
 b=copy.deepcopy(C);fn(b)
 try:check(b)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError(('accepted mutation',label))
reject('wrong C1 source pin',lambda c:c['source_pins'].__setitem__('C1_witness','0'*64))
reject('wrong source P0 position',lambda c:c['source_terms'].__setitem__('source_P0',7385))
reject('forged proof-parent hash',lambda c:c['parent_pins']['gamma10'].__setitem__('certificate_sha256','0'*64))
reject('reversed source clause order',lambda c:c['definitions']['source_clauses'].reverse())
reject('incorrect right association',lambda c:c['conjunction_steps'][0].__setitem__('source_suffix',c['definitions']['SourceP0']))
reject('omitted final conjunct',lambda c:c['proof'].pop(11))
reject('duplicate Gamma9 in place of Gamma10',lambda c:c['proof'][11].__setitem__('index',9))
reject('out of range import',lambda c:c['proof'][1].__setitem__('index',11))
reject('receipt as axiom',lambda c:c['proof'][1].__setitem__('rule','REVIEW_PASS'))
reject('unchecked substitution rule',lambda c:c['proof'][1].__setitem__('rule','SUBST'))
reject('wrong CALL operator',lambda c:c['proof'][0].__setitem__('export','unprovedConjunction'))
mi=next(j for j,r in enumerate(C['proof'])if r['rule']=='MP')
reject('self-referential MP',lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
reject('wrong MP antecedent',lambda c:c['proof'][-1]['args'].__setitem__(1,1))
reject('unconditional target',lambda c:c.__setitem__('output',c['definitions']['TargetP0']))
reject('wrong endpoint row',lambda c:c.__setitem__('endpoint',100))
reject('wrong suffix target',lambda c:c['conjunction_steps'][-1].__setitem__('target_suffix',c['definitions']['SourceP0']))
# Native negative bypasses the exact-hash success cache entirely.
bad=copy.deepcopy(libs[PINS['gamma10']['certificate_sha256']][0]);root=bad['templates'][-1]
j=next(j for j,r in enumerate(root['proof'])if r['rule']=='MP');root['proof'][j]['args'][0]=j
try:replay(bad)
except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append('corrupt actual Gamma10 native derivation')
else:raise AssertionError('corrupt native parent accepted')
assert len(t)<50000 and time.monotonic()-START<25
report={'status':'INDEPENDENT_FINITE_LINKED_NATIVE_PASS','certificate_sha256':CP,'source_pins':C['source_pins'],'source_terms':C['source_terms'],'source_clause_order':SRC,'target_clause_order':DST,'free_labels':[1,17],'association':'right-associated eleven-fold AND','unique_native_parents':native_checks,'actual_child_roots':11,'linked_rows':len(out),'paid_conjunction_maps':10,'negative_controls':negative,'working_terms':len(t),'seconds':time.monotonic()-START,'reader_sha256':hashlib.sha256(SELF.read_bytes()).hexdigest(),'scope':'Exact P0_1065 to P0_7385 only. Full PS requires its separate support alpha and guarded lift. No U/X0 or kernel claim.'}
rpath=E/'old-side-ps-p0-assembly-independent-check.json'
with rpath.open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
rh=hashlib.sha256(rpath.read_bytes()).hexdigest()
note=f'''Independent old-side PS P0 assembly review: PASS

Certificate {CP} proves the exact implication P0_1065 -> C1 P0_7385, with free labels {{1,17}}. I independently recovered both matrices by walking the actual specialized-C2 and C1 witness U/P formulas. The specialized old-U side was also checked against capture-safe substitution of the original C2 whole witness. Both matrices are the stated right-associated eleven-conjunct formulas, in the exact source order recorded in the receipt.

All seven distinct child libraries and the actual 99-template operations library were replayed under the unchanged strict Q218 native reader. Each imported root is a closed finite native derivation of its exact clause implication, with its instantiated numeric inequalities checked. None is supplied by a review receipt. The operations library's implication-congruence and identity formulas were checked directly. All 102 link rows then replayed; the ten conjunction maps establish every successive suffix implication through ordinary CALL and MP.

The current packet uses operations hash {OP}. The preserved original generator attempted a 97-template library missing the required export and emitted no proof; version2 uses the correct existing99 library. This is a documented failed attempt, not a defect in the reviewed packet.

{len(negative)} targeted negative controls were rejected, including wrong source/order/association, omitted Gamma10, a receipt used as a proof rule, unsupported substitution, invalid CALL/MP and a genuinely corrupted native Gamma10 proof replayed outside the success cache. Full positive replay and controls took {report['seconds']:.3f} seconds. No proof tree or large numeral was expanded. No producer generator was executed in this review.

Reader {SELF.name}, SHA256 {report['reader_sha256']}.
Receipt {rpath.name}, SHA256 {rh}.

Scope: complete finite linked-native P0 implication only. Selected support20->21 alpha and the whole guarded PS implication remain separate. This does not complete U, X0, or a kernel theorem. No correction required.
'''
np=E/'old-side-ps-p0-assembly-independent-review.txt'
with np.open('x',encoding='utf-8')as f:f.write(note)
print(json.dumps({'status':report['status'],'seconds':report['seconds'],'native_libraries':len(native_checks),'negative_controls':len(negative),'review_sha256':hashlib.sha256(np.read_bytes()).hexdigest(),'receipt_sha256':rh,'reader_sha256':report['reader_sha256']},indent=2))
