"""Exact old-side PS assembly intake only; no native proof emission or replay."""
from pathlib import Path
import hashlib,json,time
from datetime import datetime,timezone
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';start=time.monotonic()
p=H/'build-native-old-side-ps-gamma4-forward.py';pin='142bc9d9355aefd3f6e1131c7b9adaefb9232ba3aa9808b6ff3355af7a4469f6';assert hashlib.sha256(p.read_bytes()).hexdigest()==pin
q={'__file__':str(p)};exec(compile(p.read_text(encoding='utf-8-sig').split('\nstart=time.monotonic();steps.clear()')[0],str(p),'exec'),q)
parse,subst,fv,labs=q['parse'],q['subst'],q['fv'],q['labs'];sp,w=q['sp'],q['w'];A=parse(sp,1071);B=parse(w,7436)
def parts(a,r,s):
 assert a[:2]==('Q',r);dr,j=a[2][1:];assert j[:2]==('Q',s);ds,j=j[2][1:];well,j=j[1:];subset,p0=j[1:];return[dr,ds,well,subset,p0]
sa=parts(A,17,20);tb=parts(B,17,21)
assert fv(A)==fv(B)=={1,40}and fv(sa[-1])==fv(tb[-1])=={1,17}
inner=A[2][2];assert inner[:2]==('Q',20)
aligned=('Q',17,('I',sa[0],('Q',21,subst(inner[2],20,21))))
ca=parts(aligned,17,21);assert ca[:4]==tb[:4]and ca[-1]==sa[-1]and ca[-1]!=tb[-1]
assert subst(sa[-1],20,21)==sa[-1]
sourceids=[297,329,396,436,478,555,621,695,841,924,1035];targetids=[6617,6649,6716,6756,6798,6875,6941,7015,7161,7244,7355]
assert q['sclauses']==sourceids and q['tclauses']==targetids
batches=[('gamma0-1',[0,1],'b1464039f9323d799ab49c4c8666208637cc22106031981ac441fa07cde5a965','76a56357ef6bb821cd319df473115a55a4f888879f81930ab52406944e4d909f'),('gamma2-3',[2,3],'d5014cf3762816cb133eec0527d5289e1972e3923f4d2547e050f2f0ba1a6ede','168bbec8e927ca06c27b7ceb4fb4f8642687cd47796c32dce8094275f5bed923'),('gamma4',[4],'517021c28fd5fad5d45842f35962d8982d4b797fe06ad86afd27955e7f33303d','36aba4bcc46e2471eb027f29244b3866aab6fdc7d2e0f7b9e555ce6670788c21'),('gamma5',[5],'48f720511d3295d5749e2d336c1ee6b0c65797b6f1519ed1a5cd27ae186e8514','dcc48a72bc61f9d5ef01a53249b0d7b0cf41a670ce1200e656f44683419c6ac6'),('gamma6-7',[6,7],'fc9cb41c4201b8f685f9883c4cf35a492145546d7216873c68e39ab72877acd7','d93d97d75c2192a8e42bdb71fdf952b15e45adaf9ea901dc616b777dd5c39aef'),('gamma8-9',[8,9],'f7d6767006986ae460281f06d979bd9b303e6b79aba40fbcc8affb6aab802b5a','1c97d1661e53ca899c770f968a92cd8b297a214f06a36f5e8151615b46841886'),('gamma10',[10],'0128aac66776884f5377aca9c1b35d03872787367529889e6715df6a663fd3b9',None)]
children=[];unique=[]
for tag,indices,sha,review in batches:
 p=H/('native-old-side-ps-'+tag+'-forward-certificate.json');raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==sha;c=json.loads(raw)
 item={'path':str(p.relative_to(W)).replace('\\','/'),'sha256':sha,'indices':indices,'bytes':len(raw)}
 if review:
  rp=E/('old-side-ps-'+tag+'-independent-review.txt');assert hashlib.sha256(rp.read_bytes()).hexdigest()==review;item['independent_review']={'path':str(rp.relative_to(W)).replace('\\','/'),'sha256':review}
 unique.append(item)
 for k in indices:
  name='oldSidePSGamma'+str(k)+'SpecializedC2ToC1';root=next(t for t in c['templates']if t['name']==name)
  assert parse(c,root['output'])==('I',parse(sp,sourceids[k]),parse(w,targetids[k]))
  children.append({'index':k,'source_clause':sourceids[k],'target_clause':targetids[k],'native_export':name,'certificate_sha256':sha,'path':item['path'],'independent_review':item.get('independent_review')})
children.sort(key=lambda z:z['index']);assert[k['index']for k in children]==list(range(11))
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'SOURCE_ONLY_ASSEMBLY_PLAN_NOT_NATIVE_PROOF','source_specialization_sha256':q['SP'],'C1_witness_sha256':q['WP'],'source_PS':1071,'target_PS':7436,'source_P0':1065,'target_P0':7385,'source_clause_order':sourceids,'target_clause_order':targetids,'PS_free':[1,40],'P0_free':[1,17],'source_parameter_binders':[17,20],'target_parameter_binders':[17,21],'after_selected_support20_to21':{'all_four_outer_guards_exactly_match':True,'P0_unchanged':True,'source_P0_contains_label20':20 in labs(sa[-1]),'source_P0_contains_label21':21 in labs(sa[-1])},'children':children,'unique_native_children':unique,'remaining_administrative_reviews':[c['index']for c in children if c['independent_review']is None],'P0_expected_compact_rows':102,'seconds':time.monotonic()-start}
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-start<25
with(H/'old-side-ps-assembly-input-manifest.json').open('xb')as f:f.write(raw)
print(json.dumps({'sha256':hashlib.sha256(raw).hexdigest(),'unreviewed':report['remaining_administrative_reviews'],'outer':report['after_selected_support20_to21'],'bytes':len(raw),'seconds':report['seconds']},indent=2))
