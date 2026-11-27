"""Paid canonical C1 Total to the exact old composition-witness Total."""
from pathlib import Path
import hashlib,json,copy,time
H=Path(__file__).resolve().parent
setup=H/'build_native_c2_canonical_empty_antecedent.py';assert hashlib.sha256(setup.read_bytes()).hexdigest()=='657cc420b412ac88ed6d39c3207eb12296a54b0488bb061d3f62bed76921bfe4'
exec(compile(setup.read_text().split('try:\n f,r=align')[0],str(setup),'exec'))
START=time.monotonic()
def T(k,*a):
 key=(k,*a)
 if key not in ix:
  assert len(terms)<50000 and time.monotonic()-START<25;ix[key]=len(terms);terms.append(list(key))
 return ix[key]
witness=load(H/'native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86')
def split_and(c,j):
 ts=c['terms'];ff=next(i for i,t in enumerate(ts)if t==['NUM',1]);z=ts[j];assert z[0]=='I'and z[2]==ff;m=ts[z[1]];nn=ts[m[2]];assert m[0]==nn[0]=='I'and nn[2]==ff;return m[1],nn[1]
oldR,oldTotal=split_and(witness,witness['definitions']['Fun_f31_X11_Y34']);newR,newTotal=split_and(source,8258)
assert (oldR,oldTotal,newR,newTotal)==(33260,34016,8142,8255)
A=parse(witness,oldTotal);B=parse(source,newTotal);assert fv(A)==fv(B)=={1,17,23}
# Versioned local proof-node bound matches the explicitly authorized50k cap.
def node(k,args,form,hyps=()):
 key=(k,tuple(args),form)
 if key not in ni:
  assert len(nodes)<50000 and time.monotonic()-START<25;ni[key]=len(nodes);nodes.append((k,tuple(args),form,frozenset(hyps)))
 return ni[key]
@lru_cache(None)
def align_one(a,b):
 assert time.monotonic()-START<25 and fv(a)==fv(b)
 if a==b:steps['identity']+=1;return identity(enc(a))
 for oldp,newp,name in [(100,4096,'neighborhoodProbe100To4096'),(4096,100,'neighborhoodProbe4096To100')]:
  pair=parse_nb(a,oldp)
  if pair is not None and b==nb(newp,*pair):steps['probe_call']+=1;return call(name,*[numeral(z)for z in pair])
 assert a[0]==b[0]
 if a[0]=='I':
  steps['implication']+=1;return implication_map(enc(a[1]),enc(a[2]),enc(b[1]),enc(b[2]),align_one(b[1],a[1]),align_one(a[2],b[2]))
 assert a[0]=='Q';x,c=a[1:];y,d=b[1:]
 if x==y:steps['same_binder']+=1;return lift(numeral(x),align_one(c,d))
 steps['changed_binder']+=1;assert y not in fv(c)-{x}
 af,_=Alpha(c,x,y);return compose(af,lift(numeral(y),align_one(subst(c,x,y),d)))
try:
 r=align_one(B,A);assert nodes[r][2]==I(enc(B),enc(A))
 added=[export('canonicalC1Total23X17Y19ToOldCompositionTotal',(),r,[list(g)for g in sorted(required(r))])]
 for sc in added:
  for a,b in sc['disequalities']:assert terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]
 cert={**base,'format':'native-c1-canonical-total-input-v1','templates':prefix['templates']+added,'roots':[s['name']for s in added],'parent_certificate_sha256':PIN,'source_witness_sha256':'4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86','full_x0_sha256':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','definitions':{'CanonicalC1Total23X17Y19':enc(B),'OldCompositionTotal23X17Y19':enc(A)},'meaning':'Exact canonical C1 Total8142 implies old composition witness Total34016. All binder/probe changes are proved natively. This is only the Total conjunct, not complete Fun or C1.'}
 reader=H/'review_native_empty_relation_steps.py';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);done,sizes,depths,counts=env['ns']['replay'](cert)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and time.monotonic()-START<25
 out=H/'native-c1-canonical-total-input-certificate.json';assert not out.exists();out.write_bytes(raw)
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C1_CANONICAL_TOTAL_NATIVE_REPLAY_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'nodes':len(nodes),'templates':len(done),'rows':len(added[0]['proof']),'guards':len(added[0]['disequalities']),'alignment_steps':dict(steps),'recursive_branches':dict(branches),'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
except (AssertionError,RecursionError)as e:
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_C1_TOTAL_ATTEMPT_STOPPED','error':str(e),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
out=H/'native-c1-canonical-total-input-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
