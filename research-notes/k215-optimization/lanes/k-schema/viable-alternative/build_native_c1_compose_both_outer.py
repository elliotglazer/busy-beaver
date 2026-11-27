"""Paid second outer binder and exact two-step C1 Compose alpha conversion."""
from pathlib import Path
import hashlib,json,copy,time
H=Path(__file__).resolve().parent
p=H/'build_native_c1_compose_outer6to29.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='aa7897da9d573add9218a74a6a63f2daca1615201bd6fc46b3354823de351bee'
exec(compile(p.read_text().split('\ntry:\n')[0],str(p),'exec'))
START=time.monotonic();PP='6771addbf61f88cc0ed7e105b5146a4611eccc0686016acd5bcaba46f33bcef6';base=load(H/'native-c1-compose-outer6to29-certificate.json',PP);prefix=copy.deepcopy(base);terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
try:
 d=First[2][1];q7=First[2][2];q30=Final[2][2];assert q7[0:2]==('Q',7)and q30==('Q',30,subst(q7[2],7,30))
 f,_=Alpha(q7[2],7,30);assert nodes[f][2]==I(enc(q7),enc(q30))
 layer=implication_map(enc(d),enc(q7),enc(d),enc(q30),identity(enc(d)),f);second=lift(numeral(29),layer)
 assert nodes[second][2]==I(enc(First),enc(Final))
 whole=compose(call('c1ComposeOuter6To29'),second);assert nodes[whole][2]==I(enc(Original),enc(Final))
 added=[export(name,(),p,[list(g)for g in sorted(required(p))])for name,p in [('c1ComposeSecondOuter7To30',second),('c1ComposeBothOuterBinders',whole)]]
 for sc in added:
  for a,b in sc['disequalities']:assert terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]
 cert={**base,'format':'native-c1-compose-both-outer-v1','templates':prefix['templates']+added,'roots':[s['name']for s in added],'parent_certificate_sha256':PP,'definitions':{'OriginalCompose32530':enc(Original),'FirstOuter29Compose':enc(First),'BothOuter29_30Compose':enc(Final)},'meaning':'Actual original Compose32530 implies the exact old-layout formula with paid outer binders29/30. Inner existential33 and all old domains/App definitions remain unchanged. No canonical matrix or full Compose claim.'}
 reader=H/'review_native_empty_relation_steps.py';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);done,sizes,depths,counts=env['ns']['replay'](cert)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and time.monotonic()-START<25
 out=H/'native-c1-compose-both-outer-certificate.json';assert not out.exists();out.write_bytes(raw)
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C1_COMPOSE_BOTH_OUTER_REPLAY_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'nodes':len(nodes),'templates':len(done),'roots':{s['name']:{'rows':len(s['proof']),'guards':len(s['disequalities'])}for s in added},'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
except(AssertionError,RecursionError)as e:
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_C1_COMPOSE_BOTH_OUTER_STOPPED','error':str(e),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
out=H/'native-c1-compose-both-outer-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
