"""Static V/T/Alpha branch and interface inventory. No source is executed."""
from pathlib import Path
import argparse,ast,hashlib,json,time
START=time.monotonic();SELF=Path(__file__).resolve();O=SELF.parent;R=SELF.parents[3]
rels=[
'lanes/k-schema/viable-alternative/build_native_recursive_example.py',
'lanes/logical-basis/bb195-metatheory/native-atom-alpha.py',
'lanes/k-schema/viable-alternative/native-r-only-local-library.json',
'lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json',
'lanes/equality-seed/full-q-n-calculus/build_native_c2_gamma1_outer_alpha.py',
'lanes/logical-basis/bb195-metatheory/build-native-empty-row-supported-well.py',
'lanes/equality-seed/full-q-n-calculus/review_positive_recursive_example.py',
'lanes/k-schema/viable-alternative/positive-driver-caller-preconditions.txt',
'lanes/k-schema/viable-alternative/capture-safe-substitution-bounded-history.txt',
'lanes/q-machine/viable-alternative/positive-recursive-driver-all-input-review.txt',
'lanes/q-machine/viable-alternative/outer-native-recipe-recurrence-independent-review.txt',
'lanes/q-machine/viable-alternative/positive-native-compiler-composite-statement.txt',
'lanes/q-machine/viable-alternative/positive-native-compiler-q218-transfer.txt',
'review/q-positive-compiler-root-review.txt',
'lanes/integration/pra-proof-translation-technique-review/fixed-library-instantiation-append-lemma.txt',
]
inputs={};blobs={}
for rel in rels:
 b=(R/rel).read_bytes();assert len(b)<3*1024*1024;blobs[rel]=b
 inputs[rel]={'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
assert inputs[rels[0]]['sha256']=='03b85864995b80f6248d2ae93c03b2bc5b3f4ea2aa587be18bf1f2ce9fddb5b3'
assert inputs[rels[1]]['sha256']=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
assert inputs[rels[2]]['sha256']=='89932d741645a2add40089d7e10039f0d08b498d9441a0e5c617f74a777444f0'
assert inputs[rels[3]]['sha256']=='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
a=ast.parse(blobs[rels[0]].decode());fs={n.name:n for n in a.body if isinstance(n,ast.FunctionDef)}
functions={}
for name in ['subst','Vac','Transport','Alpha','qlift','recursive']:
 f=fs[name];functions[name]={'line':f.lineno,'end_line':f.end_lineno,'calls':sorted({n.func.id for n in ast.walk(f) if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)})}
assert all('hyp'not in functions[n]['calls']and'abstract'not in functions[n]['calls']for n in ['Vac','Transport','Alpha','qlift'])
ax_tags={n.args[0].value for n in ast.walk(a)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='ax'and isinstance(n.args[0],ast.Constant)}
assert ax_tags=={'SYM'}
static_marks={n.args[0].value for n in ast.walk(a)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='mark'and isinstance(n.args[0],ast.Constant)}
assert static_marks=={'V_false','V_atom','V_implication','V_other_binder','V_same_binder','T_identity','T_implication','T_safe_quantifier','T_capture','Alpha_identity','Alpha_main'}
assert 'T_atom_'+ 'Diagonal' not in static_marks # three dynamic atom marks are separately listed below
names={n.args[0].value for n in ast.walk(a)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='call'and isinstance(n.args[0],ast.Constant)}
names|={'step11','peirce','composition','nativeS','k'}
names|={f'rAtom{k}{d}'for k in ['First','Second','Diagonal']for d in ['Forward','Reverse']}
def interfaces(cert):
 ts=cert['terms'];ss={s['name']:s for s in cert['templates']};out={}
 for name in sorted(names):
  s=ss[name];env={p:f'p{i}'for i,p in enumerate(s['parameters'])};memo={}
  def form(i):
   if i in env:return env[i]
   if i in memo:return memo[i]
   t=ts[i]
   assert t[0]!='VAR',('unscoped',name,i)
   z=str(t[1])if t[0]=='NUM'else t[0]+'('+form(t[1])+','+form(t[2])+')'
   assert len(z)<50000;memo[i]=z;return z
  out[name]={'arity':len(s['parameters']),'output':form(s['output']),'guards':[[form(i)for i in p]for p in s['guards']],'disequalities':[[form(i)for i in p]for p in s.get('disequalities',[])]}
 return out
old=json.loads(blobs[rels[2]]);new=json.loads(blobs[rels[3]])
assert len(old['terms'])<50000 and len(new['terms'])<50000
ints=interfaces(new);assert ints==interfaces(old)
assert all(not s['guards']for s in ints.values())
assert {n for n,s in ints.items()if s['disequalities']}=={'primitiveMembershipVacuity','primitiveEqualityForallLift'}
# Local counts are a manual source-path derivation, recorded for independent
# review. They count CALL/MP/GEN/SYM nodes before library expansion, excluding
# recursive supplier nodes. apps and qlift/identity/compose are inlined.
data=[
('V_false','Vac',79,79,'A=F',[],{'CALL':1}),
('V_atom','Vac',80,81,'A=R(i,j), z notin {i,j}',[],{'CALL':1}),
('V_implication','Vac',82,84,'A=I(U,V)',['V(U,z)','V(V,z)'],{'CALL':1,'MP':2,'GEN':1}),
('V_other_binder','Vac',87,88,'A=Q(u,B), u!=z',['V(B,z)'],{'CALL':1,'MP':1,'GEN':1}),
('V_same_binder','Vac',89,93,'A=Q(z,B); w=1+max({z} union Labs(B)); C=S(B,z,w)',['Alpha(B,z,w)','V(C,z)'],{'CALL':2,'MP':4,'GEN':2}),
('T_identity','Transport',108,109,'x=y or x notin FV(A)',[],{'CALL':1}),
('T_atom_Diagonal','Transport',111,115,'A=R(x,x), x!=y',[],{'CALL':2}),
('T_atom_First','Transport',111,115,'A=R(x,j), j!=x',[],{'CALL':2}),
('T_atom_Second','Transport',111,115,'A=R(i,x), i!=x',[],{'CALL':2}),
('T_implication','Transport',116,120,'A=I(U,V)',['T(U,x,y)','T(V,x,y)'],{'CALL':2,'MP':4}),
('T_safe_quantifier','Transport',123,124,'A=Q(z,C), identity branch failed, z!=y',['T(C,x,y)'],{'CALL':2,'MP':2,'GEN':2}),
('T_capture','Transport',125,130,'A=Q(y,C), x!=y and x in FV(C); w=1+max({x,y} union Labs(C)); D=S(C,y,w)',['Alpha(C,y,w)','T(D,x,y)'],{'CALL':4,'MP':6,'GEN':2}),
('Alpha_identity','Alpha',138,139,'x=y',[],{'CALL':2,'MP':1}),
('Alpha_main','Alpha',140,149,'x!=y; B=S(A,x,y); y notin FV(A)',['T(A,x,y)','V(B,x)','V(A,y)'],{'CALL':7,'MP':12,'GEN':8,'SYM':1}),
]
branches=[]
for name,fn,l,r,condition,deps,ops in data:
 assert fs[fn].lineno<=l<=r<=fs[fn].end_lineno
 branches.append({'name':name,'function':fn,'lines':[l,r],'condition':condition,'recursive_suppliers':deps,'local_source_nodes':sum(ops.values()),'local_operations':ops,'existing_review_coverage':'positive-recursive-driver-all-input-review.txt sections 4-6','status':'SOURCE_BRANCH_INVENTORY_AND_PROPOSED_INDUCTION_BINDING'})
assert len(branches)==14 and max(len(x['recursive_suppliers'])for x in branches)==3 and max(x['local_source_nodes']for x in branches)==28
report={'status':'STATIC_BRANCH_AND_NATIVE97_INTERFACE_INVENTORY','script_sha256':hashlib.sha256(SELF.read_bytes()).hexdigest(),'inputs':inputs,'functions':functions,'native_interfaces':ints,'branches':branches,'interface_comparison':'All 25 selected public interfaces, including the optional abstraction helpers, are exactly equal after positional parameter normalization between old92 and native97. Their proofs are not assumed byte-identical.','hypothesis_path':'V/T/Alpha invokes no hyp or abstract; its only direct AX tag is SYM. Hypothesis discharge is confined to library production or separate callers.','guard_path':'call() does not check disequalities. Original Q219 example reader discharges unequal NUM literals; current native97 loader imports required() to retain declared pairs and checks their values separately.','conventional_evidence':'Existing all-input source review covers all14 branches. Existing root review accepts Q219 bounded composite conventionally; separate Q218 transfer describes exact head8 rebase and updated constants. No uncovered formula branch was found.','bound_derivation':{'rank':'2*height+phase; V,T phase0; Alpha phase1','frame_bound':'C_r=(3^(r+1)-1)/2','shared_source_nodes_bound':'28*C_r','fresh_label_bound':'L+(r+2)*(N+1), with N original occurrence count and L maximum input/request label','scope':'Derived proposed arithmetic bounds, not measured expanded proof size. Existing sharper bounded-arithmetic constructions remain separate.'},'pending_instantiation_append_review':True,'prior_metadata_correction':'v1 prose said26 interfaces although its actual comparison and output count were25; v2 corrects only that prose. No proof replay was involved.','native_replays':0,'proof_generation':False,'kernel_builds':0,'seconds':time.monotonic()-START}
assert report['seconds']<10
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<150000
ap=argparse.ArgumentParser();ap.add_argument('--receipt');args=ap.parse_args()
if args.receipt:
 p=O/args.receipt;assert p.parent.resolve()==O and p.suffix=='.json'
 with p.open('xb')as f:f.write(raw)
print(json.dumps({'script_sha256':report['script_sha256'],'report_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'branches':len(branches),'interfaces':len(ints),'seconds':report['seconds']},indent=2))
