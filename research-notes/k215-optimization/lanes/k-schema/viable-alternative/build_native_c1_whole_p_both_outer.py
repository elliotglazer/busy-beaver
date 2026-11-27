"""Actual whole-P paid outer17/21 to29/30, retaining old P0."""
from pathlib import Path
import hashlib,json,copy,time
H=Path(__file__).resolve().parent
p=H/'build_native_c1_whole_p_first_outer.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='bd2ba9f35fce06d250de6672a91c339ffc544a68283bdf4f5911dcdf8d50df4c'
exec(compile(p.read_text().split('\ntry:\n')[0],str(p),'exec'))
START=time.monotonic();PP='326d57a8975dd8278e06b0e4e8683c77f825ec3e4a96840c257b69b93e8b5e91';base=load(H/'native-c1-whole-p-first-outer-certificate.json',PP);prefix=copy.deepcopy(base);terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
assert First[2][0]=='I'and First[2][2][0:2]==('Q',21)
d=First[2][1];q21=First[2][2];q30=('Q',30,subst(q21[2],21,30));Final=('Q',29,('I',d,q30));assert fv(Final)=={1,27}
try:
 f,_=Alpha(q21[2],21,30);assert nodes[f][2]==I(enc(q21),enc(q30));step=lift(numeral(29),implication_map(enc(d),enc(q21),enc(d),enc(q30),identity(enc(d)),f));assert nodes[step][2]==I(enc(First),enc(Final))
 p=compose(call('c1WholePFirstOuter17To29'),step);assert nodes[p][2]==I(enc(Original),enc(Final));sc=export('c1WholePBothOuterBinders',(),p,[list(g)for g in sorted(required(p))])
 for a,b in sc['disequalities']:assert terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]
 cert={**base,'format':'native-c1-whole-p-both-outer-v1','templates':prefix['templates']+[sc],'roots':[sc['name']],'parent_certificate_sha256':PP,'definitions':{'OriginalP7415':enc(Original),'FirstOuter29P':enc(First),'OuterAlignedOldP29_30':enc(Final)},'meaning':'Exact actual old P7415 implies its paid outer17/21->29/30 form. Old P0, Well, domains and subset retain their original definitions with capture-safe free-role changes. No canonical P7079 claim.'}
 reader=H/'review_native_empty_relation_steps.py';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);done,sizes,depths,counts=env['ns']['replay'](cert)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and time.monotonic()-START<25
 out=H/'native-c1-whole-p-both-outer-certificate.json';assert not out.exists();out.write_bytes(raw)
 r={'status':'WHOLE_P_BOTH_OUTER_NATIVE_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'terms':len(terms),'nodes':len(nodes),'rows':len(sc['proof']),'guards':len(sc['disequalities']),'seconds':time.monotonic()-START}
except(AssertionError,RecursionError)as e:r={'status':'BOUNDED_WHOLE_P_BOTH_OUTER_STOPPED','error':str(e),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-START}
r['producer_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest();out=H/'native-c1-whole-p-both-outer-generation.json';assert not out.exists();out.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
