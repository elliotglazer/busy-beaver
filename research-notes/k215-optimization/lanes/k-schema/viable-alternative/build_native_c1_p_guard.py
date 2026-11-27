"""One exact contravariant C1 whole-P guard conversion."""
from pathlib import Path
import hashlib,json,copy,time,sys
H=Path(__file__).resolve().parent
kind=sys.argv[1];assert kind in('well','subset')
p=H/'build_native_actual_c1_compose_output.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='047567bd1289c4c2d2da0c25e7ee03a1423386fdaa9c6005ef7631af3da18f1a'
exec(compile(p.read_text().split('\ntry:\n')[0],str(p),'exec'))
START=time.monotonic();steps.clear();AP='39b2264ae1ec5c42bb94046fc34131b0e13379e047595ed27c57508259271ebd';aligned=load(H/'native-c1-whole-p-both-outer-certificate.json',AP)
def guards(c,root):
 ts=c['terms'];j=root;domains=[]
 for label in(29,30):
  z=ts[j];assert z[0]=='Q'and ts[z[1]]==['NUM',label];d,j=imp(c,z[2]);domains.append(d)
 well,j=imp(c,j);subset,p0=imp(c,j);return domains,well,subset,p0
sc=next(s for s in aligned['templates']if s['name']=='c1WholePBothOuterBinders');_,ar=imp(aligned,sc['output']);assert ar==aligned['definitions']['OuterAlignedOldP29_30'];of=guards(aligned,ar);nf=guards(source,7079)
assert of==([8128,8341],23215,8733,9149)and nf==([723,728],3209,6112,7073)
index=1 if kind=='well'else 2;oldid,newid=of[index],nf[index];A=parse(aligned,oldid);B=parse(source,newid);expected={1,29,30}if kind=='well'else{1,27,29};assert fv(A)==fv(B)==expected
try:
 f=align_one(B,A);assert nodes[f][2]==I(enc(B),enc(A));name='c1CanonicalWell29_30ToAlignedOld'if kind=='well'else'c1CanonicalSubset29_27ToAlignedOld';sc=export(name,(),f,[list(g)for g in sorted(required(f))])
 for a,b in sc['disequalities']:assert terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]
 cert={**base,'format':'native-c1-p-'+kind+'-guard-v1','templates':prefix['templates']+[sc],'roots':[name],'parent_certificate_sha256':PIN,'aligned_whole_p_sha256':AP,'full_x0_sha256':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','definitions':{'CanonicalGuard':enc(B),'AlignedOldGuard':enc(A)},'meaning':'Exact canonical whole-P '+kind+' guard'+str(newid)+' implies the actual aligned whole-P old guard'+str(oldid)+'. Paid native binders/probes; no P0 or full P7079 claim.'}
 reader=H/'review_native_empty_relation_steps.py';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);done,sizes,depths,counts=env['ns']['replay'](cert)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and time.monotonic()-START<25
 out=H/('native-c1-p-'+kind+'-guard-certificate.json');assert not out.exists();out.write_bytes(raw)
 r={'status':'C1_P_GUARD_NATIVE_PASS_PENDING_REVIEW','kind':kind,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'terms':len(terms),'nodes':len(nodes),'rows':len(sc['proof']),'guards':len(sc['disequalities']),'canonical_id':newid,'actual_aligned_old_id':oldid,'free_labels':sorted(expected),'alignment_steps':dict(steps),'seconds':time.monotonic()-START}
except(AssertionError,RecursionError)as e:r={'status':'BOUNDED_C1_P_GUARD_STOPPED','kind':kind,'error':str(e),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-START}
r['producer_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest();out=H/('native-c1-p-'+kind+'-guard-generation.json');assert not out.exists();out.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
