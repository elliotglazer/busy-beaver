"""Exact canonical C3 TotalUnique to relocated inverse input, native proof only."""
from pathlib import Path
import hashlib,json,copy,time
H=Path(__file__).resolve().parent
setup=H/'build_native_c2_canonical_empty_antecedent.py'
assert hashlib.sha256(setup.read_bytes()).hexdigest()=='657cc420b412ac88ed6d39c3207eb12296a54b0488bb061d3f62bed76921bfe4'
exec(compile(setup.read_text().split('try:\n f,r=align')[0],str(setup),'exec'))
START=time.monotonic()
WP='cbfbe4a088cc0a1b9f44805953fd80bfd9ab24bf8321e9ebe2c645d6b5682e44'
XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
witness=load(H/'native-c3-whole-witness-coordinate-certificate.json',WP)
def source_ops(c):
 ts=c['terms'];ff=next(i for i,t in enumerate(ts)if t==['NUM',1])
 def imp(j):assert ts[j][0]=='I';return ts[j][1:]
 def both(j):a,f=imp(j);assert f==ff;a,nb=imp(a);b,f=imp(nb);assert f==ff;return a,b
 def ad(j,z):assert ts[j][0]=='Q'and ts[ts[j][1]]==['NUM',z];return imp(ts[j][2])
 return imp,both,ad
si,sb,sd=source_ops(source);wi,wb,wd=source_ops(witness)
j=source['roots']['X0Inverse_X17']
for z in (19,20,21,22):
 _,j=sd(j,z)
 if z in (20,22):
  for _ in range(4 if z==20 else 3):_,j=si(j)
newbij,newout=si(j);assert (newbij,newout)==(13761,14002)
newfun,_=sb(newbij);_,newtotal=sb(newfun)
root=next(s for s in witness['templates']if s['name']=='c3_emptySourceHasTypedUInverseWitnessFixed')
prem,_=wi(root['output']);_,oldbij=wb(prem);oldfun,_=wb(oldbij);_,oldtotal=wb(oldfun)
assert (oldtotal,newtotal)==(33594,13752)
A=parse(witness,oldtotal);B=parse(source,newtotal);assert fv(A)==fv(B)=={1,17,21}
def T(k,*a):
 key=(k,*a)
 if key not in ix:
  assert len(terms)<50000 and time.monotonic()-START<25;ix[key]=len(terms);terms.append(list(key))
 return ix[key]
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
 added=[export('canonicalC3Total21X17ToOldInverseTotal',(),r,[list(g)for g in sorted(required(r))])]
 for sc in added:
  for a,b in sc['disequalities']:assert terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]
 cert={**base,'format':'native-c3-canonical-total-input-v1','templates':prefix['templates']+added,'roots':[s['name']for s in added],'parent_certificate_sha256':PIN,'source_witness_sha256':WP,'full_x0_sha256':XP,'definitions':{'CanonicalC3Total21X17':enc(B),'OldInverseTotal21X17':enc(A)},'meaning':'Exact canonical C3 TotalUnique13752 implies relocated inverse-witness TotalUnique33594. Source class17 and graph21 are fixed. Outer universal23->6, existential24->7 and uniqueness universal25->13, including local domain/Pair/probe binders, are paid native steps. The same chosen witness remains in the neighborhood equality. No complete Bij/C3 claim.'}
 reader=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1'
 env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);done,sizes,depths,counts=env['ns']['replay'](cert)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and time.monotonic()-START<25
 out=H/'native-c3-canonical-total-input-certificate.json';assert not out.exists();out.write_bytes(raw)
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C3_CANONICAL_TOTAL_NATIVE_REPLAY_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'nodes':len(nodes),'templates':len(done),'rows':len(added[0]['proof']),'guards':len(added[0]['disequalities']),'alignment_steps':dict(steps),'recursive_branches':dict(branches),'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
except (AssertionError,RecursionError)as e:
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_C3_TOTAL_ATTEMPT_STOPPED','error':str(e),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
out=H/'native-c3-canonical-total-input-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
