"""Independent raw-source and command review for Q200 goal-false rewrite; no runtime replay."""
from pathlib import Path
import sys,json,hashlib
sys.dont_write_bytecode=True
REVIEW=Path(__file__).resolve().parent
Q=REVIEW.parent/'q-machine'
sys.path.insert(0,str(REVIEW/'pa196-backend'))
import baseline as pa
sys.path.insert(0,str(Q))
import check_q_pa_words as w
s,sp=pa.s,pa.sp
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=Q/'goal-false-n.sites.json'
assert sha(source)=='bd4afc90af7cc9f34f50bff29f210068de9cbe57ff546c4d501014cb5b597721'
assert sha(Q/'dense-seed-n.sites.json')=='9c57120395491dde9267350a7ca3729ab484afd4b65cd3c04f4f65decc27fe1d'
rows=json.loads(source.read_text());tree=s.tree(rows)
inc=('CI',1);four=((inc,inc),(inc,inc));replacements=0
def one(t):
 global replacements
 if t==four:replacements+=1;return inc
 return t if s.leaf(t) else tuple(one(c) for c in t)
B=sp.serial([one(pa.mac['I']),inc]);assert replacements==1
mac={'a':pa.mac['b'],'b':pa.mac['a'],'c':pa.mac['c'],
     'I':pa.mac['I'],'E':pa.mac['E'],'A':B}
for n in range(4):mac[str(n)]=sp.serial([pa.mac['Z']]+[inc]*n)
patterns=sorted([(pa.flat(t),k) for k,t in mac.items()],key=lambda z:-len(z[0]))
word=pa.flat(tree);at=443;end=3658+len(rows)-len(pa.rows)
forest=[];tokens=[]
while at<end:
 for pattern,k in patterns:
  if at+len(pattern)<=end and word[at:at+len(pattern)]==pattern:
   tokens.append(k);at+=len(pattern)
   if k in ('I','E','A'):
    y=forest.pop();x=forest.pop();forest.append((k,x,y))
   else:forest.append(k)
   break
 else:raise AssertionError(('Unrecognized source macro',at))
assert at==end
A=lambda x,y:('A',x,y)
E=lambda x,y:('E',x,y)
I=lambda x,y:('I',x,y)
a,b,c='a','b','c'
F=E(A('0','0'),'0')
L=E(A(A(a,b),c),A(a,b));P=E(A(a,c),a);R=E(c,b)
expected=[I(L,I(I(P,'1'),R)),I(P,L),I(R,L),'3',
 I(E(c,a),I(E(c,b),E(a,b))),I(E(a,b),E(A(a,c),A(b,c))),I(E(A('0',a),'0'),'1')]
assert forest==expected
# Reconstruct the entire program from these independently stated seven rows.
def postfix(f):
 if isinstance(f,str):return [f]
 return postfix(f[1])+postfix(f[2])+[f[0]]
independent_tokens=[t for f in expected for t in postfix(f)]
assert tokens==independent_tokens
explicit=sp.apply_closed_splices(pa.tree,{(503,3658):sp.serial([mac[t] for t in tokens])})
explicit=sp.apply_closed_splices(explicit,{(50,131):mac['2']})
assert pa.flat(explicit)==word
assert s.graph_intervals(s.sites(explicit))==s.graph_intervals(rows)==s.graph_arithmetic(rows)[0]
# Also check every unchanged leaf and its CFG targets by explicit relocation.
delta=len(rows)-len(pa.rows);cfg=s.graph_intervals(rows);oldcfg=s.graph_intervals(pa.rows)
def reloc(i):
 if i<=50:return i
 if 131<=i<=503:return i-60
 if i>=3658:return i+delta
 raise AssertionError(('Reference edge enters replaced region',i))
unchanged=0
for i in list(range(50))+list(range(131,503))+list(range(3658,len(pa.rows))):
 j=reloc(i)
 assert rows[j][1:]==pa.rows[i][1:]
 assert cfg[j]==[oldcfg[i][0],[reloc(k) for k in oldcfg[i][1]]]
 unchanged+=1
# Literal arithmetic roles and aliases, using an independent encoding.
pair=lambda x,y:(x+y)*(x+y+1)//2+y
def encode(f,env):
 if isinstance(f,str):return int(f) if f.isdigit() else env[f]
 tag,x,y=f;x,y=encode(x,env),encode(y,env)
 return pair(x,y)+1 if tag=='A' else 4*pair(x,y)+(3 if tag=='E' else 0)
assert encode(A('0','0'),{})==1
assert encode(F,{})==7
assert encode(expected[-1],{'a':0})==148
assert encode(E('0','0'),{})==3
assert encode(I('0','0'),{})==0
for x in range(257):
 assert encode(expected[-1],{'a':x})>=148
# Generic command words use only the independently decoded output count,
# proven nonzero head tags, and the unchanged PA command equations.
def successor(x):return x+1 if isinstance(x,int) else w.Code('successor',(x,))
def different(x,y):
 if x==y:return False
 if isinstance(x,int) and isinstance(y,int):return x!=y
 if isinstance(x,w.Code) and x.kind=='successor' and (y==0 or y==x.args[0]):return True
 if isinstance(y,w.Code) and y.kind=='successor' and (x==0 or x==y.args[0]):return True
 return None
def top(x):
 return encode(expected[-1],{'a':x}) if isinstance(x,int) else w.I(w.Code('head',('P',x)),1)
def gate(c,D,H):
 dc,dh=different(c,D),different(c,H)
 if dc is False or dh is False:return 0
 if dc is True and dh is True:return top(D)
 return w.Code('gate',(c,D,H))
w.M=8
w.heads=lambda D,H,c,d,h:[w.Code('head',(j,D,H,c)) for j in range(6,0,-1)]+[w.Code('rho',(D,c,H,d)),2]
w.gate=gate
w.POP=[w.AX(0,0,0)]+[w.SHIFT]*10
w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*8+[w.MP(0)]
w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*9+[w.MP(0)]
t,st,d,h,D,H,c,z,b=[w.var(n) for n in ('t','st','d','h','D','H','c','z','b')]
assert w.run(w.POP,(t,w.cons(z,st),d,h))==(t,st,0,z)
assert w.run(w.PUSH,(t,st,d,h))==(0,w.cons(t,st),0,0)
assert w.run(w.DISCARD,(t,st,0,0))==(0,st,0,0)
checks=3
for j in range(1,7):
 cmd=w.DISCARD+[w.AX(c,D,H)]+[w.SHIFT]*(j+1)+w.pops(8-j)
 assert w.run(cmd,(t,st,0,0))==(w.heads(D,H,c,0,0)[j-1],st,0,0)
 checks+=1
for x in (0,1,17,w.var('arbitrary_x')):
 cmd=w.DISCARD+[w.AX(successor(x),x,0)]+w.pops(9)
 assert w.run(cmd,(t,st,0,0))==(top(x),st,0,0)
 checks+=1
# Include the literal offset1 boundary, not only offset0 and offset>=2.
for u in (0,1,w.var('u_ge_2',positive=True)):
 x=w.var('offset')
 cmd=w.DISCARD+([] if u==0 else [w.MP(u)])+[w.AX(b,x,c)]+[w.SHIFT]*8+w.POP
 assert w.run(cmd,(t,st,0,0))==(w.Code('rho',(w.add(u,x),b,c,u)),st,0,0)
 checks+=1
for ant in (0,1,w.var('antecedent_ge_2',positive=True)):
 cmd=[w.SHIFT,w.SHIFT,w.MP(b),w.AX(b,0,0)]+[w.SHIFT]*10
 assert w.run(cmd,(0,w.cons(ant,w.cons(w.I(ant,b),st)),0,0))==(None if ant==1 else (b,st,0,0))
 checks+=1
# Restored counter4 does not omit compiled refutations: initial reset then
# a nonempty suffix has minimum code33 under the inherited word coding.
cmdcode=lambda tail:pair(2,pair(0,pair(0,tail)))
assert cmdcode(pair(0,0)+1)==33
report={'status':'PASS_INDEPENDENT_SOURCE_AND_COMMAND_REVIEW',
 'source':str(source),'source_sha256':sha(source),
 'source_builder_sha256':sha(Q/'goal_false_n.py'),
 'calibration_sha256':sha(Q/'goal-false-n-calibration.txt'),
 'source_metrics':s.metrics(tree),'exact_seven_formulas':expected,
 'decoded_macro_tokens':len(tokens),'unchanged_nonemitter_instructions':unchanged,
 'entire_primitive_word_and_CFG_reconstructed':True,
 'stack_heads_above_saved_top':8,'unconditional_rows':6,
 'output_order_bottom_to_top':['saved_top','dummy2','rho8','N2_forward','N2_left','N2_right','seed3','common_origin','LEFT'],
 'guarded_top':'E(B(0,D),0) -> 1, if c != D and c != H; else0',
 'parameter_roles':{'a':'old_d+x','b':'old_h+y','c':'AX selector'},
 'symbolic_command_checks':checks,
 'pop_shift_count':10,'push_shift_count':8,'discard_shift_count':9,
 'N1_selector':'DISCARD; AX(x+1,x,0); POP^9',
 'rho8_offset_1_boundary_checked':True,
 'aliases':{'term_B00':1,'formula_truth':0,'formula_goal':1,'formula_dummy':2,'E00_seed':3,'N1_zero_antecedent':7,'N2_forward_false':1,'N1_zero_bridge':148},
 'minimum_reset_then_nonempty_suffix_word':33,
 'scope':'Independent exact source/CFG/command binding only. Parent and physical lane own the least-representative N quotient comparison. No duplicate native runtime/startup checks; no kernel or internal-PA proof claim.'}

# Package review is separate from the independently decoded source above.
summaryfile=Q/'q200-goal_false_n-summary.json'
package=Q/'q200-goal_false_n';artfile=package/'artifact.json'
summary=json.loads(summaryfile.read_text())
assert summaryfile.read_bytes()==artfile.read_bytes()
assert summary['source_sha256']==sha(source) and summary['states']==200
assert summary['source_metrics']==report['source_metrics']
for pkey,hkey in [('native_table','native_sha256'),('dense_table','dense_sha256'),('source_commands_receipt','source_commands_receipt_sha256'),('calibration','calibration_sha256')]:
 assert sha(Path(summary[pkey]))==summary[hkey]
assert summary['native_sha256']=='f2b922aa8c420b59175b79d61a1ee4364ee24b1737eaa99f72505c9171932ef5'
assert summary['dense_sha256']=='77c3810d99d924fce0127d8557206aae2eaa155b080d6c2da815c158f7353e9e'
contract=json.loads((package/'source-contract.json').read_text())
assert contract==summary['source_contract']
assert contract['uniform_rows']==7 and contract['heads_before_saved_top']==8
assert contract['N2_forward_false']==1 and contract['N1_zero_antecedent']==7 and contract['bridge_instance']==148
assert contract['complete_N1_selector']=='DISCARD; AX(x+1,x,0); POP^9'
def read_table(path):
 table={};start=0
 for line in path.read_text().splitlines():
  if line.startswith('#! start '):start=int(line[9:]);continue
  q,b,w,d,z=line.split();q,b,w,z=map(int,(q,b,w,z))
  assert b in(0,1) and w in(0,1) and d in('L','R') and(q,b)not in table
  table[q,b]=(w,1 if d=='R'else-1,z)
 return start,table
ns,T=read_table(Path(summary['native_table']));ds,D=read_table(Path(summary['dense_table']))
labels=[74]+sorted({q for q,b in T}-{74})
assert len(labels)==200 and 254 not in labels
assert ns==74 and ds==0 and summary['native_halt']==254 and summary['dense_halt']==200
assert set(T)=={(q,b)for q in labels for b in(0,1)} and set(D)=={(q,b)for q in range(200)for b in(0,1)}
rename={q:i for i,q in enumerate(labels)};rename[254]=200
for(q,b),(w,d,z)in T.items():assert D[rename[q],b]==(w,d,rename[z])
reach={74};todo=[74]
for q in todo:
 for bit in(0,1):
  z=T[q,bit][2]
  if z!=254 and z not in reach:reach.add(z);todo.append(z)
rtfile=Path(summary['runtime']['receipt']);assert sha(rtfile)==summary['runtime']['receipt_sha256']
rt=json.loads(rtfile.read_text())
assert rt['status']=='PASS' and not rt['failures'] and not rt['native_box_mismatches']
assert rt['source_sha256']==sha(source) and rt['table_sha256']==summary['native_sha256']
assert sha(Path(rt['source']))==sha(source) and sha(Path(rt['table']))==summary['native_sha256']
assert rt['cases_checked']==rt['expected_cases']==summary['runtime']['cases']==sum(2 if op=='CD'else 1 for _,op,_ in rows)==3483
assert rt['frame_gap_constant']==summary['runtime']['base_gap']==64
assert rt['checker_sha256']==sha(REVIEW.parent/'pra-machine/check_pra_runtime64.py')
assert rt['runtime_sha256']==sha(REVIEW/'pa196-backend/runtime_footprint.py')
read={tuple(k)for k in rt['coverage']['read_rows']};unread={tuple(k)for k in rt['coverage']['unread_rows']}
assert read|unread==set(T) and not read&unread
bootfile=Q/'pa-q-first-ax-bootstrap.json'
assert sha(bootfile)=='12988a9a5a74226e5a73f391906aad573ca303518e02e6e77aca6eacff3b2b2a'
boot=json.loads(bootfile.read_text());bs=summary['startup'];frame=boot['final_frame']
assert bs['complete_tape_head_state_and_used_rows_checked']
assert bs['steps']==boot['steps']==128704 and bs['entry_ordinal']==frame['site']==50 and bs['gap']==frame['gap_marker']==77
assert bs['logical_registers']==frame['logical_registers']==[4,0,0,0,0,0,0,0,0]
assert bs['physical_file']==frame['physical_file']
for key in boot['used_rows']:assert T[tuple(key)]==pa.T[tuple(key)]
ones=set(frame['relative_ones']);bits=''.join(str(int(i in ones))for i in range(77))
assert [i for i,(path,_,_)in enumerate(rows)if bits.startswith(path)]==[50]
box=json.loads((REVIEW/'pa196-backend/native-box-protected-rows.json').read_text())
for row in box['rows']:assert T[row['q'],row['read']]==(row['write'],row['direction'],row['target'])
prior=json.loads((REVIEW/'q-no-right-independent-review.json').read_text())
old_formulas=prior['exact_seven_formulas']
assert json.loads(json.dumps(expected[1:]))==old_formulas[1:]
assert old_formulas[0][2][1][2]==json.loads(json.dumps(F))
assert expected[0][2][1][2]=='1'
report.update(status='PASS_INDEPENDENT_Q200_SOURCE_AND_PACKAGE_REVIEW',
 artifact_sha256=sha(artfile),native_sha256=summary['native_sha256'],dense_sha256=summary['dense_sha256'],
 states=200,complete_transitions=len(T),reachable_working_states=len(reach),dense_native_bijection=True,
 exact_single_formula_change='N2_forward replaces relative false E(B(0,0),0)=7 by formula goal1; other six rows identical',
 prior_no_RIGHT_review_sha256=sha(REVIEW/'q-no-right-independent-review.json'),
 runtime_receipt_sha256=sha(rtfile),retained_runtime_cases=3483,runtime_checker_sha256=rt['checker_sha256'],
 retained_startup_steps=128704,startup_reference_sha256=sha(bootfile),
 startup_packager_sha256=sha(Q/'package_adjunction.py'),
 startup_check='package_adjunction.py performs complete candidate128704-step replay, root84/head match, complete relative tape and used-row equality, then unique source leaf50 parse from all77 tape bits; independent review verifies retained frame parse and used-row identity without replay',
 candidate_startup_source_path=rows[50][0],guard_and_source_contract_match=True,
 scope='Independent exact seven-row source/CFG/command binding and small package/hash/dense-table/retained-runtime/startup review. Physical lane owns two-way refutation mathematics. No duplicate runtime or startup replay; no new kernel/internal-PA theorem.')
(REVIEW/'q200-independent-review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k not in('exact_seven_formulas','output_order_bottom_to_top')},indent=2))
