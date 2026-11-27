"""Independent bounded source/rule audit; not a Check218(L) proof replay.
No producer audit or receipt is imported. Actual source parsing is rerun read-only.
"""
from pathlib import Path
import ast,copy,contextlib,hashlib,io,json,runpy,sys,time
sys.dont_write_bytecode=True
START=time.perf_counter(); SELF=Path(__file__).resolve(); OUT=SELF.parent; ROOT=SELF.parents[3]
PINS={
 'lanes/integration/pra-proof-translation-technique-review/fixed-library-instantiation-append-lemma.txt':'493e289904945ec4a99e45cdc6b18d8a8c3ee3496d8efa8d66374983ac65a36d',
 'lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c',
 'lanes/logical-basis/bb195-metatheory/native-r-only-library-q218.json':'3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36',
 'lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py':'e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e',
 'lanes/logical-basis/bb195-metatheory/check-native-library-q218.py':'b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750',
 'lanes/k-schema/viable-alternative/packed-native-proof-q218-r00-v1.py':'eb9537dc55b8df6b5cf39dec79e3ffbac6cfd624803dba56b10d2159a61f9248',
 'lanes/logical-basis/bb195-metatheory/packed-native-proof.py':'df715a49722157d8089e227d98dec759f9346ddc53a64b4d5e17ad1efff3b78f',
 'lanes/logical-basis/bb195-metatheory/packed-native-proof-delta0.txt':'efefdfc15af708b96571ddbfdeebd25156898b135125bd2efb17aae2f5180b98',
 'lanes/q-machine/viable-alternative/positive-native-compiler-q218-transfer.txt':'6dabe785ea8103d2f1169386a6cd0ab399eaf4b0309c682ca6cad0de13f28932',
 'lanes/q-machine/viable-alternative/q-full218/source.sites.json':'70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd',
 'lanes/k-schema/viable-alternative/audit_q218_logical_delta.py':'07f98fa1278ad36f4e677759f5ade3ba4d801a1e322850fe89bfe1f606083624',
 'lanes/q-machine/full-first-order/as_baseline.py':'e6cd87de33c408c89a4d4cca2531b14033e6050214eb28816d302a2297eb62bb',
 'lanes/formula-encoding/pa196-backend/baseline.py':'06016d8956b070fa930fe0fd2144cb46d914a7da95aa375920a03731b4ba209d',
}
inputs={}; blobs={}
for rel,pin in PINS.items():
 raw=(ROOT/rel).read_bytes(); assert len(raw)<3*1024**2
 assert hashlib.sha256(raw).hexdigest()==pin,rel
 inputs[rel]={'sha256':pin,'bytes':len(raw)};blobs[rel]=raw
L=json.loads(blobs['lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json'])
B=json.loads(blobs['lanes/logical-basis/bb195-metatheory/native-r-only-library-q218.json'])
assert L['terms'][:len(B['terms'])]==B['terms'] and L['templates'][:len(B['templates'])]==B['templates']
assert len(L['terms'])==7694 and len(L['templates'])==97
assert max(t[1]for t in L['terms']if t[0]=='NUM')==4096
assert max(len(t['proof'])for t in L['templates'])==499
assert max(len(t['parameters'])for t in L['templates'])==6
# Only length/interface metadata is scanned. No formula proof replay occurs here.
lengths={}; nonfinal=[]; totalrows=0; counts={}
for k,t in enumerate(L['templates']):
 assert t['name']not in lengths
 end=t['endpoint'];assert 0<=end<len(t['proof'])
 if end!=len(t['proof'])-1:nonfinal.append([t['name'],end,len(t['proof'])])
 offsets=[]; cost=[]; n=0
 for j,r in enumerate(t['proof']):
  rule=r['rule'];counts[rule]=counts.get(rule,0)+1;totalrows+=1
  c=lengths[r['args'][0]]if rule=='CALL'else 1
  if j<=end:offsets.append(n);cost.append(c);n+=c
 assert offsets[end]+cost[end]-1==n-1 and 1<=n<=499**(k+1)
 lengths[t['name']]=n
# Independently spell all primitive ASTs with syntactic F represented by 1.
I=lambda a,b:['I',a,b];Q=lambda x,a:['Q',x,a];R=lambda a,b:['R',a,b];E=lambda a,b:['E',a,b]
N=lambda a:I(a,1);EX=lambda x,a:N(Q(x,N(a)));AND=lambda a,b:N(I(a,N(b)))
a,b,c,u='a','b','c','u'; z=E(a,b);v=R(a,b);X=R(z,v);Y=R(a,v);Z=E(v,b)
T=EX(z,Q(v,AND(I(I(Y,Z),X),I(X,I(Y,Z)))))
Ev=I(E(a,b),Q(c,E(a,b)));Mv=I(R(a,b),Q(c,R(a,b)))
gate=N(I(T,I(Ev,N(Mv))));oldgate=N(I(Ev,I(Mv,N(T))))
want={1:I(EX(a,Q(a,b)),b),2:I(Q(a,Q(b,c)),Q(b,Q(a,c))),3:I(R(a,b),I(E(a,c),R(c,b))),4:I(E(a,b),I(R(c,a),R(c,b))),5:EX(a,E(b,a)),6:I(Q(a,b),I(Q(a,I(b,c)),Q(a,c))),7:I(E(a,b),E(b,a)),8:gate,9:I(I(I(c,u),a),I(I(a,c),I(b,c)))}
def compile_nodes(nodes,ns):exec(compile(ast.fix_missing_locations(ast.Module(body=copy.deepcopy(nodes),type_ignores=[])),str(SELF),'exec'),ns)
def canon(t):
 if isinstance(t,(tuple,list)):return[canon(x)for x in t]
 return 1 if t=='F' else t
reader=ast.parse(blobs['lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py'])
adapter=ast.parse(blobs['lanes/logical-basis/bb195-metatheory/check-native-library-q218.py'])
ns={};compile_nodes([n for n in reader.body if isinstance(n,ast.FunctionDef)and n.name!='check'],ns)
ns['old_gate']=ns['expected_gate'];compile_nodes([n for n in adapter.body if isinstance(n,ast.FunctionDef)and n.name=='new_gate'],ns)
assert canon(ns['new_gate']('a','b','c'))==gate
assert canon(ns['old_gate']('a','b','c'))==oldgate and oldgate!=gate
branch=next(n for n in ast.walk(reader)if isinstance(n,ast.If)and ast.unparse(n.test)=="kind == 'R8'")
arities={1:2,2:3,3:3,4:3,5:2,6:3,7:2,8:3,9:4}
names={1:'H1',2:'H2',3:'H3',4:'H4',5:'H5',6:'H6',7:'SYM',8:'GATE',9:'R8'}
rulechecks=[]
for head in range(1,10):
 guards=[]; args=[a,b,c,u][:arities[head]]
 if head==9:args+=['witness']
 def order(x,y,w,lt):guards.append(['order',x,y,w,lt])
 def neq(x,y,ss):guards.append(['neq',x,y]);return True
 env={'I':I,'Q':Q,'R':R,'E':E,'ex':EX,'kind':names[head],'args':args,'order_proof':order,'neq':neq,'lt':'assumptions','ne_set':'disequalities','expected_gate':ns['new_gate'],'inject':lambda t,e:canon(t)}
 compile_nodes([branch],env);assert env['result']==want[head],head
 if head==9:assert guards==[['order',u,a,'witness','assumptions']]
 elif head==8:assert guards==[['neq',c,a],['neq',c,b]]
 else:assert guards==[]
 rulechecks.append(names[head])
packed=ast.parse(blobs['lanes/k-schema/viable-alternative/packed-native-proof-q218-r00-v1.py'])
# Compare the actual numeric validator's nine formula bodies symbolically;
# only its two numeric assertions are removed in this AST comparison, separately
# retained and exercised in the real numeric guard controls below.
class DropAssert(ast.NodeTransformer):
 def visit_Assert(self,n):return ast.copy_location(ast.Pass(),n)
fd=[n for n in packed.body if isinstance(n,ast.FunctionDef)and n.name in ('EX','AND','CADJ','GATE','ax_formula')]
penv={'I':I,'Q':Q,'R':R,'E':E,'N':N};compile_nodes([DropAssert().visit(copy.deepcopy(n))for n in fd],penv)
for h in range(1,10):assert penv['ax_formula'](h,[a,b,c,u])==want[h]
# Actual read-only parse of primary Q218 emitter, not its saved audit receipt.
parsepath=ROOT/'lanes/k-schema/viable-alternative/audit_q218_logical_delta.py'
oldargv=sys.argv[:];sys.argv=[str(parsepath)]
try:
 with contextlib.redirect_stdout(io.StringIO()):parsed=runpy.run_path(str(parsepath))
finally:sys.argv=oldargv
assert canon(parsed['records'][218]['forms'][1])==gate
assert parsed['records'][218]['source_sha256']==L['source_pin']
# Tiny genuine primitive AX/GEN/MP history exercises root and absolute offsets.
num={'MAX_BITS':1<<21,'MAX_ROWS':128,'AX':0,'MP':1,'GEN':2,'ARITY':arities}
compile_nodes([n for n in packed.body if isinstance(n,ast.FunctionDef)and n.name!='main'],num)
rs=[num['ax'](9,0,0,0,0)]
rs.append(num['gen'](rs,0,0));rs.append(num['ax'](6,0,0,0))
rs.append(num['mp'](rs,2,1));rs.append(num['mp'](rs,3,1))
assert all(num['row_valid'](rs,i)for i in range(5))
# Append the three-row H6/MP/MP portion after a valid two-row prefix.
assert rs[2][3:6]==[0,0,0] and rs[3][3:5]==[2,1] and rs[4][3:5]==[3,1]
value,width=num['pack'](rs,roots=(3,4));decoded,roots=num['unpack'](value,width)
assert decoded==rs and roots==(3,4) and num['check'](value,width)==[rs[3][2],rs[4][2]]
assert num['R'](0,0)==1 and num['I'](0,0)==0 # distinct syntax can alias
negative=[]
def reject(name,f):
 try:f()
 except (AssertionError,ValueError,IndexError,KeyError):negative.append(name);return
 raise AssertionError(('unexpected success',name))
reject('R8 violated numeric <=',lambda:num['ax'](9,0,0,0,1))
reject('gate c equals a',lambda:num['ax'](8,0,2,0))
reject('gate c equals b',lambda:num['ax'](8,2,0,0))
assert num['ax'](9,0,0,0,0)[2]==0 # equality/zero allowed
for name,row,field,new in [('MP forward reference',3,3,3),('GEN forward reference',1,3,1),('MP wrong conclusion',4,2,1),('reserved field',0,10,1),('unknown primitive tag',0,0,3)]:
 bad=copy.deepcopy(rs);bad[row][field]=new;v,w=num['pack'](bad);assert num['check'](v,w)is None;negative.append(name)
assert num['check'](value+(1<<width),width)is None;negative.append('width header mismatch')
assert num['check'](value+(1<<(width*(4+12*len(rs)))),width)is None;negative.append('nonzero high tail')
assert oldgate!=gate;negative.append('Q219 gate rejected as exact Q218 AST')
report={'status':'CONDITIONAL_CONVENTIONAL_APPEND_LEMMA_PASSES_INDEPENDENT_REVIEW','lemma_sha256':PINS[next(iter(PINS))],'checker_sha256':hashlib.sha256(SELF.read_bytes()).hexdigest(),'inputs':inputs,'library_metadata':{'templates':97,'terms':7694,'total_unexpanded_rows':totalrows,'max_rows':499,'max_parameters':6,'nonfinal_selected_endpoints':nonfinal,'max_emitted_length_metadata':max(lengths.values()),'rule_counts':counts},'actual_rule_body_comparisons':rulechecks,'source_parse':{'Q218_source_sha256':parsed['records'][218]['source_sha256'],'interval':[2449,4548],'parsed_primary_gate_matches':True,'unchanged_outside_gate_instructions':len(parsed['outside'])},'tiny_numeric_checks':{'rows':5,'root_map':[3,4],'bits':value.bit_length(),'zero_aliases_checked':True,'R8_equality_checked':True,'negative_controls':negative},'mathematical_review':'See independent-review.txt; the code checks finite source identities and controls, not the universal theorem. Check218(L) remains an explicit premise.','scope':{'full_native_library_replays':0,'expanded_library_proof_rows':0,'PRA_formalization':False,'full_Vac_Transport_Alpha_correctness':False,'machine_simulation':False},'seconds':time.perf_counter()-START}
assert report['seconds']<20
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1024**2
with (OUT/'audit-receipt.json').open('xb')as f:f.write(raw)
print(json.dumps({'status':report['status'],'seconds':report['seconds'],'checker_sha256':report['checker_sha256'],'receipt_sha256':hashlib.sha256(raw).hexdigest(),'negative_controls':len(negative),'max_emitted_length_metadata':max(lengths.values())}))