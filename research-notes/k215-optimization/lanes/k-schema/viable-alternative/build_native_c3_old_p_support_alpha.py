"""One paid old-C3 P support binder19->20 step under unchanged outer17."""
from pathlib import Path
import hashlib,json,copy,time
H=Path(__file__).resolve().parent
setup=H/'build_native_c2_canonical_empty_antecedent.py';assert hashlib.sha256(setup.read_bytes()).hexdigest()=='657cc420b412ac88ed6d39c3207eb12296a54b0488bb061d3f62bed76921bfe4'
exec(compile(setup.read_text().split('try:\n f,r=align')[0],str(setup),'exec'))
START=time.monotonic();QDIR=W/'lanes/q-machine/viable-alternative'
WP='cbfbe4a088cc0a1b9f44805953fd80bfd9ab24bf8321e9ebe2c645d6b5682e44';CP='c7c6d53bded9484ab0ae9fbe4643bf8812906551eaba60790662ddb55d467953'
witness=load(H/'native-c3-whole-witness-coordinate-certificate.json',WP);cycle=load(QDIR/'native-c3-cycle-p-outer-certificate.json',CP)
def source_ops(c):
 ts=c['terms'];ff=ts.index(['NUM',1])
 def im(j):assert ts[j][0]=='I';return ts[j][1:]
 def both(j):a,f=im(j);assert f==ff;a,b=im(a);b,f=im(b);assert f==ff;return a,b
 def ex(j,z):q,f=im(j);assert f==ff and ts[q][0]=='Q'and ts[ts[q][1]]==['NUM',z];b,f=im(ts[q][2]);assert f==ff;return b
 return im,both,ex
wi,wb,we=source_ops(witness);ci,cb,ce=source_ops(cycle)
s=next(s for s in witness['templates']if s['name']=='c3_emptySourceHasTypedUInverseWitnessFixed');_,out=wi(s['output']);_,j=wb(we(out,23));typed,graphs=wb(we(j,24));_,j=wb(typed);_,j=wb(j);oldP,_=wb(j);assert oldP==7415
cycleP=cycle['definitions']['OriginalP7415'];assert cycleP==8713
Original=parse(witness,oldP);Target=parse(cycle,cycleP);assert fv(Original)==fv(Target)=={1,23}
assert Original[:2]==('Q',17)and Original[2][0]=='I';d,q19=Original[2][1:];assert q19[:2]==('Q',19)
q20=('Q',20,subst(q19[2],19,20));First=('Q',17,('I',d,q20));assert fv(First)=={1,23}
def fields(a):
 assert a[:2]==('Q',17)and a[2][0]=='I';dr,inner=a[2][1:];assert inner[:2]==('Q',20)and inner[2][0]=='I';ds,b=inner[2][1:];assert b[0]=='I';well,b=b[1:];assert b[0]=='I';subset,p0=b[1:];return {'Drow':dr,'Dsupport':ds,'Well':well,'Subset':subset,'P0':p0}
f=fields(First);t=fields(Target);assert all(f[k]==t[k]for k in('Drow','Dsupport','Well','Subset'))and f['P0']!=t['P0']
def T(k,*a):
 key=(k,*a)
 if key not in ix:
  assert len(terms)<50000 and time.monotonic()-START<25,('term/time cap',len(terms));ix[key]=len(terms);terms.append(list(key))
 return ix[key]
def node(k,args,form,hyps=()):
 key=(k,tuple(args),form)
 if key not in ni:
  assert len(nodes)<50000 and time.monotonic()-START<25,('node/time cap',len(nodes));ni[key]=len(nodes);nodes.append((k,tuple(args),form,frozenset(hyps)))
 return ni[key]
try:
 af,_=Alpha(q19[2],19,20);assert nodes[af][2]==I(enc(q19),enc(q20))
 under_guard=implication_map(enc(d),enc(q19),enc(d),enc(q20),identity(enc(d)),af)
 r=lift(numeral(17),under_guard);assert nodes[r][2]==I(enc(Original),enc(First))
 sc=export('oldC3POuterSupport19To20',(),r,[list(g)for g in sorted(required(r))]);assert not(sc['parameters']or sc['guards'])
 for a,b in sc['disequalities']:assert terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]
 defs={'OldInverseC3P7415':enc(Original),'SupportAlignedOldC3P17_20':enc(First),'CyclePAntecedent8713':enc(Target),'UnchangedOldP0':enc(f['P0']),'CycleAntecedentP0':enc(t['P0'])}
 cert={**base,'format':'native-c3-old-p-support-alpha-v1','templates':prefix['templates']+[sc],'roots':[sc['name']],'parent_certificate_sha256':PIN,'source_witness_sha256':WP,'cycle_outer_sha256':CP,'source_P_term':7415,'cycle_antecedent_term':8713,'definitions':defs,'meaning':'Actual old inverse C3 P7415 implies its exact capture-safe outer support19->20 form beneath outer17. The four domain/Well/Subset fields then literally match cycle-P antecedent8713. Original P0 is preserved and remains unconverted. No complete old-side join or P/U/C3 claim.'}
 reader=M/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';bd=[]
 for st in ast.parse(reader.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  bd.append(st)
 env={'__file__':str(reader)};exec(compile(ast.Module(body=bd,type_ignores=[]),str(reader),'exec'),env);done,sizes,depths,counts=env['ns']['replay'](cert)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and time.monotonic()-START<25,('artifact/time cap',len(raw))
 out=H/'native-c3-old-p-support-alpha-certificate.json';assert not out.exists();out.write_bytes(raw)
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C3_OLD_P_SUPPORT_ALPHA_NATIVE_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'nodes':len(nodes),'templates':len(done),'rows':len(sc['proof']),'guards':len(sc['disequalities']),'recursive_branches':dict(branches),'seconds':time.monotonic()-START,'source_witness_sha256':WP,'cycle_outer_sha256':CP,'unchanged_fields':['Drow','Dsupport','Well','Subset'],'open_field':'P0','producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
except(AssertionError,RecursionError)as err:
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_C3_OLD_P_SUPPORT_ALPHA_STOPPED','error':str(err),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
out=H/'native-c3-old-p-support-alpha-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
