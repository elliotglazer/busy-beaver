from pathlib import Path
import ast,copy,json,hashlib,time
from functools import lru_cache
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
H=ROOT/'lanes/equality-seed/full-q-n-calculus';S=ROOT/'lanes/k-schema/viable-alternative'
init=H/'build_native_c2_gamma1_outer_alpha.py';assert hashlib.sha256(init.read_bytes()).hexdigest()=='b6b192d174cda3ea6e4e74155ce9ac589eaee2f1950ebe2db09f65825d615c78'
exec(compile(init.read_text().split('source=load(')[0],str(init),'exec'),globals())
exec(compile(ast.Module(body=[n for n in ast.parse(init.read_text()).body if isinstance(n,ast.FunctionDef) and n.name=='align_one'],type_ignores=[]),str(init),'exec'),globals())
XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';OP='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535';WP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
x=load(S/'x0-full-definition-block-v1.json',XP);o=load(S/'native-c2-whole-witness-coordinate-certificate.json',WP);u=load(ROOT/'lanes/q-machine/viable-alternative/native-old-u-four-outer-linked-certificate.json',OP)
FULL=subst(parse(o,7385),17,28);A=subst(parse(o,6941),17,28);TARGET=parse(x,12822)
def both(a):
 assert a[0]=='I' and a[2]==ff;a=a[1];assert a[0]=='I' and a[2][0]=='I' and a[2][2]==ff;return a[1],a[2][1]
def clauses(a):
 out=[]
 for _ in range(10):b,a=both(a);out.append(b)
 return out+[a]
assert A==clauses(FULL)[6] and TARGET==clauses(parse(x,13158))[6]
assert fv(A)==fv(TARGET)=={1,28}
assert parse(u,1214)==parse(u,u['definitions']['AlignedOldPT'])==subst(parse(o,7457),42,26)
up=parse(u,1214);assert up[:2]==('Q',17) and up[2][2][:2]==('Q',20)
assert up[2][2][2][2][2][2]==parse(o,7385)
def ad(a,z):assert a[:2]==('Q',z) and a[2][0]=='I';return a[2][1:]
def exd(a,z):
 assert a[0]=='I' and a[2]==ff and a[1][:2]==('Q',z) and a[1][2][0]=='I' and a[1][2][2]==ff
 return both(a[1][2][1])
def fields(a,roles):
 pr,ps,rr,ss,u,v=roles;dpr,a=ad(a,pr);dps,a=ad(a,ps);assert a[0]=='I';wp,a=a[1:]
 dr,a=exd(a,rr);ds,a=exd(a,ss);wo,fil=both(a);du,a=ad(fil,u);dv,mat=ad(a,v)
 fw,bw=both(mat);assert fw[0]==bw[0]=='I';ap,rhs=fw[1:];assert bw[1:]==(rhs,ap);ar,appdiag=both(rhs)
 return dict(WellParam=wp,WellOutput=wo,Filter=fil,AppOutput=ap,AppSource=ar,AppParameter=appdiag,domains=(dpr,dps,dr,ds,du,dv))
original=fields(A,(12,21,22,23,6,7));actual=fields(TARGET,(30,31,32,33,34,35))
changes=[]
@lru_cache(None)
def outer(a):
 if a[0] in ('F','R'):return a
 if a[0]=='I':return ('I',outer(a[1]),outer(a[2]))
 v,b=a[1:];n={12:30,21:31,22:32,23:33}.get(v,v)
 if n!=v:
  assert n not in fv(b)-{v};changes.append((v,n));b=subst(b,v,n)
 return ('Q',n,outer(b))
C=outer(A);assert changes==[(12,30),(21,31),(22,32),(23,33)]
c=fields(C,(30,31,32,33,6,7));fil=c['Filter'];assert fil[:2]==('Q',6)
fil=('Q',34,subst(fil[2],6,34));assert fil[2][0]=='I' and fil[2][2][:2]==('Q',7)
inside=fil[2][2];fil=('Q',34,('I',fil[2][1],('Q',35,subst(inside[2],7,35))))
@lru_cache(None)
def replacement(a):
 if a==c['Filter']:return fil
 if a[0] in ('F','R'):return a
 if a[0]=='I':return ('I',replacement(a[1]),replacement(a[2]))
 return ('Q',a[1],replacement(a[2]))
B=replacement(C);middle=fields(B,(30,31,32,33,34,35));assert fv(B)=={1,28}
assert fv(middle['AppOutput'])=={1,32,34,35} and fv(middle['AppSource'])=={1,28,34,35} and fv(middle['AppParameter'])=={1,30,34}
try:
 p=align_one(A,B);assert nodes[p][2]==I(enc(A),enc(B))
 sc=export('outputPTGamma6OldToOuterMemberAligned',(),p,[list(z) for z in sorted(required(p))])
 assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in sc['disequalities'])
 defs={'OriginalOldGamma6':enc(A),'OuterMemberAlignedOldGamma6':enc(B),'ActualGamma6':enc(TARGET)}
 for k in ('WellParam','WellOutput','Filter','AppOutput','AppSource','AppParameter'):defs['Aligned'+k]=enc(middle[k]);defs['Actual'+k]=enc(actual[k])
 cert={**base,'format':'native-u-output-pt-gamma6-outer-member-alpha-v1','templates':prefix['templates']+[sc],'roots':[sc['name']],'parent_certificate_sha256':PIN,'paid_outer_u_sha256':OP,'whole_witness_sha256':WP,'full_x0_sha256':XP,'source_P0_Gamma6':[7385,6941,13158,12822],'definitions':defs,'meaning':'Paid forward output PT Gamma6, exact whole S(oldP0_7385,17,28) clause6 to actual12822. Outer12/21/22/23 to30/31/32/33 and Filter-only member6/7 to34/35. Old definition bodies stay intact, with parameter App(A,x,x); full Gamma6 requires exact remaining leaves.','authoring_caps':{'terms':50000,'proof_dag_nodes':50000,'seconds':25,'bytes':3*2**20}}
 reader=H/'review_native_r00_erasure.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='92919e8e1571540dcc260f45f77c9b74a5223fd472f72a2ea059bcb53d4b7b35';part=[]
 for st in ast.parse(reader.read_text()).body:
  if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
  part.append(st)
 env={'__file__':str(reader)};exec(compile(ast.Module(body=part,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
 def check(c):
  assert c['templates'][:97]==prefix['templates'] and c['terms'][:len(prefix['terms'])]==prefix['terms']
  assert c['source_P0_Gamma6']==[7385,6941,13158,12822] and c['definitions']==defs
  assert c['templates'][-1]['output']==I(enc(A),enc(B)) and c['roots']==[sc['name']]
  return replay(c)
 done,sizes,depths,counts=check(cert);negative=[]
 def bad(label,edit):
  c=copy.deepcopy(cert);edit(c)
  try:check(c)
  except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
  else:raise AssertionError('accepted negative '+label)
 bad('wrong Gamma source',lambda c:c['source_P0_Gamma6'].__setitem__(1,8764))
 bad('wrong actual clause',lambda c:c['source_P0_Gamma6'].__setitem__(3,6141))
 bad('unproved literal target',lambda c:c['templates'][-1].__setitem__('output',I(enc(A),enc(TARGET))))
 bad('invented substitution',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','SUBST'))
 bad('missing first guard',lambda c:c['templates'][-1]['disequalities'].pop(0))
 bad('missing last guard',lambda c:c['templates'][-1]['disequalities'].pop())
 mi=next(i for i,r in enumerate(sc['proof']) if r['rule']=='MP');gi=next(i for i,r in enumerate(sc['proof']) if r['rule']=='GEN')
 bad('MP forward',lambda c:c['templates'][-1]['proof'][mi]['args'].__setitem__(0,len(sc['proof'])))
 bad('GEN forward',lambda c:c['templates'][-1]['proof'][gi]['args'].__setitem__(1,len(sc['proof'])))
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and time.monotonic()-start<25
 dest=H/'native-u-output-pt-gamma6-outer-member-certificate.json';assert not dest.exists();dest.write_bytes(raw)
 report={'status':'NATIVE_OUTPUT_PT_GAMMA6_OUTER_MEMBER_PASS_PENDING_REVIEW','utc':datetime.now(timezone.utc).isoformat(),'certificate_sha256':hashlib.sha256(raw).hexdigest(),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'bytes':len(raw),'templates':98,'rows':len(sc['proof']),'guards':len(sc['disequalities']),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-start,'steps':dict(steps),'negative_controls':negative,'proof_tree_nodes_symbolic_only':sizes[sc['name']],'proof_tree_depth':depths[sc['name']],'scope':cert['meaning']}
 dest=H/'native-u-output-pt-gamma6-outer-member-generation.json';assert not dest.exists();dest.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
except Exception as ex:
 import traceback
 print(json.dumps({'status':'BOUNDED_STOP','error':str(ex),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-start,'steps':dict(steps)}));traceback.print_exc();raise SystemExit(1)
