from pathlib import Path
import ast,copy,json,hashlib,time
from functools import lru_cache
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
H=ROOT/'lanes/equality-seed/full-q-n-calculus';S=ROOT/'lanes/k-schema/viable-alternative'
init=H/'build_native_c2_gamma1_outer_alpha.py';assert hashlib.sha256(init.read_bytes()).hexdigest()=='b6b192d174cda3ea6e4e74155ce9ac589eaee2f1950ebe2db09f65825d615c78'
exec(compile(init.read_text().split('source=load(')[0],str(init),'exec'),globals())
exec(compile(ast.Module(body=[n for n in ast.parse(init.read_text()).body if isinstance(n,ast.FunctionDef) and n.name=='align_one'],type_ignores=[]),str(init),'exec'),globals())
XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';OP='39b2264ae1ec5c42bb94046fc34131b0e13379e047595ed27c57508259271ebd';WP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'
x=load(S/'x0-full-definition-block-v1.json',XP);o=load(S/'native-c1-whole-p-both-outer-certificate.json',OP)
A=parse(o,9047);TARGET=parse(x,6881)
def both(a):
 assert a[0]=='I' and a[2]==ff;a=a[1];assert a[0]=='I' and a[2][0]=='I' and a[2][2]==ff;return a[1],a[2][1]
def clauses(a):
 out=[]
 for _ in range(10):b,a=both(a);out.append(b)
 return out+[a]
assert A==clauses(parse(o,9149))[8] and TARGET==clauses(parse(x,7073))[8]
assert fv(A)==fv(TARGET)=={1,29}
def ad(a,z):assert a[:2]==('Q',z) and a[2][0]=='I';return a[2][1:]
def exd(a,z):
 assert a[0]=='I' and a[2]==ff and a[1][:2]==('Q',z) and a[1][2][0]=='I' and a[1][2][2]==ff
 return both(a[1][2][1])
def fields(a,roles):
 ar,asu,br,bsu,rr,ss,u,v,z=roles;da,a=ad(a,ar);dsa,a=ad(a,asu);assert a[0]=='I';wa,a=a[1:]
 db,a=ad(a,br);dsb,a=ad(a,bsu);assert a[0]=='I';wb,a=a[1:]
 dr,a=exd(a,rr);ds,a=exd(a,ss);wo,fil=both(a);du,a=ad(fil,u);dv,mat=ad(a,v)
 fw,bw=both(mat);assert fw[0]==bw[0]=='I';ap,rhs=fw[1:];assert bw[1:]==(rhs,ap);arapp,rest=both(rhs);nbf,inner=both(rest);dz,edges=exd(inner,z);appa,appb=both(edges)
 return dict(WellA=wa,WellB=wb,WellOutput=wo,Filter=fil,AppOutput=ap,AppSource=arapp,AppParameterA=appa,AppParameterB=appb,Nb=nbf,InnerDomain=dz,domains=(da,dsa,db,dsb,dr,ds,du,dv,dz))
original=fields(A,(20,12,22,31,27,28,6,7,30));actual=fields(TARGET,(31,32,33,34,35,36,37,38,39))
# Change only the unique selected binder, specifying its true capture-safe
# target. The proof below pays every such change through native Alpha.
def rename_one(a,x,y):
 changed=[]
 @lru_cache(None)
 def walk(b):
  if b[0] in ('F','R'):return b
  if b[0]=='I':return ('I',walk(b[1]),walk(b[2]))
  if b[1]==x:
   assert y not in fv(b[2])-{x};changed.append(b);return ('Q',y,subst(b[2],x,y))
  return ('Q',b[1],walk(b[2]))
 result=walk(a);assert len(changed)==1,(x,y,len(changed));return result
C=rename_one(A,20,31)
# The old second support31 must now be101. Its bound occurrences, including
# the support Well field, are retained, while free A31 stays distinct.
probe=fields(C,(31,12,22,101,27,28,6,7,30));assert fv(probe['WellB'])=={1,22,101}
changes=[(20,31),(12,32),(22,33),(101,34),(27,35),(28,36)]
for x,y in changes[1:]:C=rename_one(C,x,y)
c=fields(C,(31,32,33,34,35,36,6,7,30));fil=c['Filter'];assert fil[:2]==('Q',6)
fil=('Q',37,subst(fil[2],6,37));assert fil[2][0]=='I' and fil[2][2][:2]==('Q',7)
inside=fil[2][2];fil=('Q',37,('I',fil[2][1],('Q',38,subst(inside[2],7,38))))
fil=rename_one(fil,30,39)
@lru_cache(None)
def replacement(a):
 if a==c['Filter']:return fil
 if a[0] in ('F','R'):return a
 if a[0]=='I':return ('I',replacement(a[1]),replacement(a[2]))
 return ('Q',a[1],replacement(a[2]))
B=replacement(C);middle=fields(B,(31,32,33,34,35,36,37,38,39));assert fv(B)=={1,29}
assert fv(middle['AppOutput'])=={1,35,37,38} and fv(middle['AppSource'])=={1,29,37,38}
assert fv(middle['AppParameterA'])=={1,31,39} and fv(middle['AppParameterB'])=={1,33,38,39}
assert fv(middle['Nb'])=={37,38} and fv(middle['InnerDomain'])=={1,39}
try:
 p=align_one(A,B);assert nodes[p][2]==I(enc(A),enc(B))
 sc=export('c1Gamma8OldToOuterMemberAligned',(),p,[list(z) for z in sorted(required(p))])
 assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in sc['disequalities'])
 defs={'OriginalOldGamma8':enc(A),'OuterMemberAlignedOldGamma8':enc(B),'ActualGamma8':enc(TARGET)}
 for k in ('WellA','WellB','WellOutput','Filter','AppOutput','AppSource','AppParameterA','AppParameterB','Nb','InnerDomain'):defs['Aligned'+k]=enc(middle[k]);defs['Actual'+k]=enc(actual[k])
 cert={**base,'format':'native-c1-gamma8-outer-member-alpha-v1','templates':prefix['templates']+[sc],'roots':[sc['name']],'parent_certificate_sha256':PIN,'aligned_c1_p_sha256':OP,'whole_witness_sha256':WP,'full_x0_sha256':XP,'source_P0_Gamma8':[9149,9047,7073,6881],'definitions':defs,'meaning':'Paid C1 Gamma8 outer20/12/22/31/27/28 to31/32/33/34/35/36, with captured support31 first freshened to101, plus Filter-only members6/7 to37/38 and inner30 to39. Old definitions stay intact with inner App(A,z,z) and App(B,z,y); full Gamma8 requires remaining leaves.','authoring_caps':{'terms':50000,'proof_dag_nodes':50000,'seconds':25,'bytes':3*2**20}}
 reader=H/'review_native_r00_erasure.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='92919e8e1571540dcc260f45f77c9b74a5223fd472f72a2ea059bcb53d4b7b35';part=[]
 for st in ast.parse(reader.read_text()).body:
  if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
  part.append(st)
 env={'__file__':str(reader)};exec(compile(ast.Module(body=part,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
 def check(c):
  assert c['templates'][:97]==prefix['templates'] and c['terms'][:len(prefix['terms'])]==prefix['terms']
  assert c['source_P0_Gamma8']==[9149,9047,7073,6881] and c['definitions']==defs
  assert c['templates'][-1]['output']==I(enc(A),enc(B)) and c['roots']==[sc['name']]
  return replay(c)
 done,sizes,depths,counts=check(cert);negative=[]
 def bad(label,edit):
  c=copy.deepcopy(cert);edit(c)
  try:check(c)
  except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
  else:raise AssertionError('accepted negative '+label)
 bad('wrong Gamma source',lambda c:c['source_P0_Gamma8'].__setitem__(1,8764))
 bad('wrong actual clause',lambda c:c['source_P0_Gamma8'].__setitem__(3,6141))
 bad('unproved literal target',lambda c:c['templates'][-1].__setitem__('output',I(enc(A),enc(TARGET))))
 bad('invented substitution',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','SUBST'))
 bad('missing first guard',lambda c:c['templates'][-1]['disequalities'].pop(0))
 bad('missing last guard',lambda c:c['templates'][-1]['disequalities'].pop())
 mi=next(i for i,r in enumerate(sc['proof']) if r['rule']=='MP');gi=next(i for i,r in enumerate(sc['proof']) if r['rule']=='GEN')
 bad('MP forward',lambda c:c['templates'][-1]['proof'][mi]['args'].__setitem__(0,len(sc['proof'])))
 bad('GEN forward',lambda c:c['templates'][-1]['proof'][gi]['args'].__setitem__(1,len(sc['proof'])))
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and time.monotonic()-start<25
 dest=H/'native-c1-gamma8-outer-member-certificate.json';assert not dest.exists();dest.write_bytes(raw)
 report={'status':'NATIVE_C1_GAMMA8_OUTER_MEMBER_PASS_PENDING_REVIEW','utc':datetime.now(timezone.utc).isoformat(),'certificate_sha256':hashlib.sha256(raw).hexdigest(),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'bytes':len(raw),'templates':98,'rows':len(sc['proof']),'guards':len(sc['disequalities']),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-start,'steps':dict(steps),'negative_controls':negative,'proof_tree_nodes_symbolic_only':sizes[sc['name']],'proof_tree_depth':depths[sc['name']],'scope':cert['meaning']}
 dest=H/'native-c1-gamma8-outer-member-generation.json';assert not dest.exists();dest.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
except Exception as ex:
 import traceback
 print(json.dumps({'status':'BOUNDED_STOP','error':str(ex),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-start,'steps':dict(steps)}));traceback.print_exc();raise SystemExit(1)
