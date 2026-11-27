"""Independent source-only audit of complete canonical input-P Gamma2."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
START=time.monotonic();W=Path(__file__).resolve().parents[3]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
BASE=W/'lanes/integration/q-parameter-well-review/review_parameter_well.py'
assert sha(BASE)=='fa374c55eb4831e2abda73591a2b4258336acf48903fd86930ff27a7438d853b'
s=BASE.read_text();cut='r=source_check(c);source_negatives=[]';assert s.count(cut)==1
g={'__file__':str(BASE)};exec(compile(s.split(cut)[0],str(BASE),'exec'),g)
ts=g['ts'];mk=g['mk'];num=g['num'];I=g['imp'];Q=g['quant'];F=g['F'];pair=g['pair'];both=g['both'];ad=g['all_d'];ed=g['ex_d'];free=g['free'];sub=g['replace_free'];normal=g['alpha_normal']
N=lambda x:I(x,F);AND=lambda a,b:N(I(a,N(b)))
ED=lambda v,d,b:N(Q(v,N(AND(d,b))))
R=lambda a,b:mk('R',num(a),num(b));DOM=lambda row,p:Q(p,I(R(1,p),R(row,p)))
G0=g['conjuncts'](g['common'])[2];ULT=g['conjuncts'](g['mp'][-1])[2]
assert G0==sub(g['at']('canonical',7436),31,26)
assert ULT==g['at']('fields',1092)
G1=g['align_prefix'](G0)
d28,j=ad(G1,28);d29,j=ad(j,29);WA0,S0=pair(j)
e28,j=ad(ULT,28);e29,j=ad(j,29);WA1,S3=pair(j)
def rename_all_pair(j,v0,v1,n0,n1):
 v,b=pair(j,'Q');assert v==num(v0)
 guard,rest=pair(sub(b,v0,n0));v,b=pair(rest,'Q');assert v==num(v1)
 return Q(n0,I(guard,Q(n1,sub(b,v1,n1))))
S1=rename_all_pair(S0,35,36,30,31)
d30,j=ad(S1,30);d31,j=ad(j,31);WB0,C0=pair(j)
e30,j=ad(S3,30);e31,j=ad(j,31);WB1,C3=pair(j)
def rename_ex(j,old,new):
 q,f=pair(j);assert f==F;v,b=pair(q,'Q');assert v==num(old)and new not in free(j)
 return N(Q(new,sub(b,old,new)))
z=rename_ex(C0,37,32);dr,j=ed(z,32);j=rename_ex(j,38,33);C1=ED(32,dr,j)
ds,wf0=ed(j,33);W0,F0=both(wf0)
er,j=ed(C3,32);es,wf1=ed(j,33);W1,F1=both(wf1)
C2=ED(32,er,ED(33,es,wf0))
keys=['G0','G1','ULT','S0','S1','S3','WA0','WA1','WB0','WB1','C0','C1','C2','C3','W0','W1','F0','F1','wf0','wf1','d28','d29','d30','d31','e28','e29','e30','e31','dr','ds','er','es']
EXPECTED={k:globals()[k]for k in keys}
assert (d28,d29,d30,d31,e28,e29,e30,e31,dr,ds,er,es)==tuple(DOM(r,p)for r,p in [(28,34),(29,35),(30,36),(31,37),(28,29),(29,30),(30,31),(31,32),(32,38),(33,39),(32,33),(33,34)])
assert all(free(v)=={1,26}for v in[G0,G1,ULT])
assert WA0==g['B']and WA1==g['A']
assert normal(G0)==normal(G1)==normal(ULT)
assert normal(S0)==normal(S1)==normal(S3)
assert normal(C0)==normal(C1)==normal(C2)==normal(C3)
# Reuse only the inspected independent expanded-language parser class, not its driver.
PARSER=W/'lanes/integration/q-gamma0-independent-source-review/review_source.py'
assert sha(PARSER)=='8bfb95310148c5bb82571c22681b2fcb1f99619e8bbb79f6ce0263ec5fcd0cf0'
classes=[n for n in ast.parse(PARSER.read_text(encoding='utf-8-sig')).body if isinstance(n,ast.ClassDef)and n.name=='Read'];assert len(classes)==1
exec(compile(ast.Module(body=classes,type_ignores=[]),str(PARSER),'exec'))
rd=Read()
for a,r,c in[(WA0,28,29),(WA1,28,29),(WB0,30,31),(WB1,30,31),(W0,32,33),(W1,32,33)]:rd.well(a,r,c)
def check_filter(j,x,y):
 xx,b=rd.alld(j);yy,b=rd.alld(b);assert(xx,yy)==(x,y)
 out,condition=rd.iff(b);src,disj=both(condition);na,bapp=pair(disj);aapp=rd.neg(na)
 rd.app(out,32,x,y);rd.app(src,26,x,y);rd.app(aapp,28,x,y);rd.app(bapp,30,x,y)
 return [out,src,aapp,bapp]
apps0=check_filter(F0,39,40);apps1=check_filter(F1,34,35)
SEM=W/'lanes/equality-seed/full-q/concrete-interpretation'
for f,pin in g['data']['canonical']['sources'].items():assert sha(SEM/f)==pin
D=W/'lanes/integration/q-gamma2-complete'
PINS={
 'complete':'4e0f21dfacf75cfebdec8d4dc388ee8f6a71f141784e86c8047bc7b773c0c174',
 'outer':'882f014720ff8b796500002d3825ea5bccae1b3837068c9764a8ea6185d1fc69',
 'second':'0e9864edae658d29461676c9c51a9455034e88c8e214eb4c3a12b2fbf4c42617',
 'witness':'155a04210034efa772554f66504990bbfc3e45d77632bcb65c01a9448e53cc0f',
 'second_well':'065db483424f0429429b064492e6bf85256c0c898cfead71dbe12d1a1899bd78',
 'output_well':'e6325ebd26047f79c88d5fc886314a6e3c0ac9033fe7b0f5cc3aeb1b8301ffff',
 'filter':'d98397afaa8263ae375200b24565210718d84eb20f2a116f2fcdb28d9f320f04'}
docs={};inputs={}
for k,pin in PINS.items():
 p=D/('native-gamma2-complete-linked-certificate.json'if k=='complete'else 'native-gamma2-'+k+'-certificate.json')
 raw=p.read_bytes();assert len(raw)<3*1048576 and sha(p)==pin
 docs[k]=json.loads(raw);assert len(docs[k]['terms'])<50000
 inputs[k]={'path':str(p.relative_to(W)),'sha256':pin,'bytes':len(raw),'terms':len(docs[k]['terms'])}
def reader(c):
 @lru_cache(None)
 def at(j):
  a=c['terms'][j]
  if a[0]=='NUM':return num(a[1])
  assert a[0]in('I','Q','R','E')and all(type(n)is int and 0<=n<j for n in a[1:])
  return mk(a[0],at(a[1]),at(a[2]))
 return at
positions={'clause_index':2,'original_gamma2':7436,'target_gamma2':1092,'original_p0':8078,'target_p0':1836,'whole_p0_substitution':[31,26]}
sourcepins={'canonical_X0':g['PINS']['canonical'][1],'intermediate_U':g['PINS']['whole_u'][1],'field_intake':g['PINS']['fields'][1]}
def check_complete(c):
 at=reader(c);assert c['format']=='complete-canonical-input-p-gamma2-linked-v1'and c['export']=='canonicalInputPGamma2ToIntermediate'
 assert c['source_positions']==positions and c['source_pins']==sourcepins
 assert {k:at(v)for k,v in c['definitions'].items()}==EXPECTED
 assert at(c['output'])==I(G0,ULT)==at(c['proof'][c['endpoint']]['formula'])
 for k,pin in PINS.items():
  if k!='complete':assert c['parent_pins'][k]==pin
check_complete(docs['complete'])
for k,a,b in [('outer',G0,G1),('second',S0,S1),('witness',C0,C1),('second_well',WB1,WB0),('output_well',W0,W1),('filter',F0,F1)]:
 c=docs[k];at=reader(c);r=c['templates'][-1]
 assert {k:at(v)for k,v in c['definitions'].items()}==EXPECTED
 assert len(c['templates'])==98 and c['templates'][:97]==g['par']['templates']
 assert c['terms'][:len(g['par']['terms'])]==g['par']['terms']
 assert r['name']=='canonicalInputPGamma2_'+k and c['roots']==[r['name']]
 assert not r['parameters']and not r['guards']and at(r['output'])==I(a,b)
 assert c['canonical_X0_pin']==sourcepins['canonical_X0']and c['source_U_pin']==sourcepins['intermediate_U']and c['field_intake_pin']==sourcepins['field_intake']
 assert all(c['terms'][u][0]==c['terms'][v][0]=='NUM'and c['terms'][u][1]!=c['terms'][v][1]for u,v in r['disequalities'])
first=g['data']['candidate'];assert g['maps']['candidate'][first['templates'][-1]['output']]==I(WA1,WA0)
neg=[]
for label,edit in[
 ('wrong original clause',lambda c:c['source_positions'].__setitem__('original_gamma2',7476)),
 ('wrong target clause',lambda c:c['source_positions'].__setitem__('target_gamma2',1132)),
 ('missing first input-Well',lambda c:c['definitions'].__setitem__('WA0',c['definitions']['S0'])),
 ('missing second input-Well',lambda c:c['definitions'].__setitem__('WB0',c['definitions']['C0'])),
 ('first Well substituted for second',lambda c:c['definitions'].__setitem__('WB0',c['definitions']['WA0'])),
 ('reversed second-Well polarity',lambda c:c['definitions'].__setitem__('WB1',c['definitions']['WB0'])),
 ('unconditional target',lambda c:c.__setitem__('output',c['definitions']['ULT'])),
 ('wrong output witnesses',lambda c:c['definitions'].__setitem__('C1',c['definitions']['C0'])),
 ('unconverted full filter',lambda c:c['definitions'].__setitem__('F1',c['definitions']['F0']))]:
 c=copy.deepcopy(docs['complete']);edit(c)
 try:check_complete(c)
 except(AssertionError,KeyError,ValueError,TypeError,IndexError):neg.append(label)
 else:raise AssertionError(('source corruption accepted',label))
for label,check in[
 ('A App substituted for B App',lambda:rd.app(apps1[2],30,34,35)),
 ('bound-source App substituted for A App',lambda:rd.app(apps1[1],28,34,35))]:
 try:check()
 except AssertionError:neg.append(label)
 else:raise AssertionError(('operand corruption accepted',label))
# Gamma3 has identical binders but conjunction rather than Gamma2's disjunction.
g3=g['conjuncts'](g['mp'][-1])[3]
for v in (28,29):_,g3=ad(g3,v)
_,g3=pair(g3)
for v in (30,31):_,g3=ad(g3,v)
_,g3=pair(g3)
for v in (32,33):_,g3=ed(g3,v)
_,g3=both(g3)
try:check_filter(g3,34,35)
except AssertionError:neg.append('actual Gamma3 conjunction substituted for Gamma2 disjunction')
else:raise AssertionError('conjunction accepted as disjunction')
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_GAMMA2_SOURCE_STATEMENT_PASS','reviewer_sha256':sha(Path(__file__)),'independent_source_reader_sha256':sha(BASE),'independent_expanded_grammar_parser_sha256':sha(PARSER),'inputs':inputs,'positions':positions,'source_pins':sourcepins,'source_path_reconstructed':True,'whole_P0_substitution_before_selection':True,'support32_to27_identity':True,'exact_interface_definitions':keys,'parameter_binders':[28,29,30,31],'two_distinct_input_Well_conditions':True,'input_Well_directions':['WA1 -> WA0','WB1 -> WB0'],'output_Well_direction':'W0 -> W1','same_output_witnesses':[32,33],'source_members':[39,40],'target_members':[34,35],'expanded_App_grammar_checks':8,'expanded_Well_grammar_checks':6,'filter':'App(output32,x,y) iff App(source26,x,y) AND (App(A28,x,y) OR App(B30,x,y))','parameter_domain_probe_changes_contravariant':[[28,29,34],[29,30,35],[30,31,36],[31,32,37]],'witness_domain_probe_changes_covariant':[[32,38,33],[33,39,34]],'shared_first_Well_exact_export_match':True,'negative_controls':neg,'seconds':time.monotonic()-START,'native_replay_performed':False,'scope':'Exact source/statement audit only; root independently audits native proof and linked consumption. No whole P0/P/U/X0, literal-machine or kernel theorem.','documentation_note':'All six components retain an inherited Nb100/Nb4096 meaning description. Their exact roots, output statements, scope and all interface definitions correctly describe the Gamma2 components.'}
p=Path(__file__).with_name('source-review.json');assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:v for k,v in report.items()if k!='inputs'},indent=2))
