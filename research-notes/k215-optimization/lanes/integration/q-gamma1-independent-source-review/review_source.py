"""Independent source/statement review. No producer import or native proof replay."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import copy,hashlib,json,time
START=time.monotonic()
W=Path(__file__).resolve().parents[3]
BASE=W/'lanes/integration/q-parameter-well-review/review_parameter_well.py'
D=W/'lanes/integration/q-gamma1-complete'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(BASE)=='fa374c55eb4831e2abda73591a2b4258336acf48903fd86930ff27a7438d853b'
src=BASE.read_text();cut='r=source_check(c);source_negatives=[]';assert src.count(cut)==1
g={'__file__':str(BASE)};exec(compile(src.split(cut)[0],str(BASE),'exec'),g)
# This is the inspected independent source-reader prefix, ending before replay.
ts=g['ts'];mk=g['mk'];num=g['num'];I=g['imp'];Q=g['quant'];F=g['F'];pair=g['pair'];both=g['both'];ad=g['all_d'];ed=g['ex_d'];free=g['free'];sub=g['replace_free'];normal=g['alpha_normal']
N=lambda x:I(x,F)
AND=lambda a,b:N(I(a,N(b)))
ED=lambda v,d,b:N(Q(v,N(AND(d,b))))
AD=lambda v,d,b:Q(v,I(d,b))
R=lambda a,b:mk('R',num(a),num(b))
DOM=lambda row,p:Q(p,I(R(1,p),R(row,p)))
G0=g['cg'][1];G1=g['pg'][1];ULT=g['tg'][1]
g28,j=ad(G1,28);g29,j=ad(j,29);PW0,C0=pair(j)
e28,j=ad(ULT,28);e29,j=ad(j,29);PW1,C3=pair(j)
# Rename only actual existential binders, with capture-avoiding body substitution.
def rename_ex(j,old,new):
 q,f=pair(j);assert f==F
 v,b=pair(q,'Q');assert v==num(old)
 assert new not in free(j)
 return N(Q(new,sub(b,old,new)))
z=rename_ex(C0,35,30);dr,j=ed(z,30);j=rename_ex(j,36,31);C1=ED(30,dr,j)
ds,wf0=ed(j,31);W0,F0=both(wf0)
er,j=ed(C3,30);es,wf1=ed(j,31);W1,F1=both(wf1)
C2=ED(30,er,ED(31,es,wf0))
EXPECTED={k:globals()[k] for k in ['G0','G1','ULT','PW0','PW1','C0','C1','C2','C3','W0','W1','F0','F1','wf0','wf1','g28','g29','e28','e29','dr','ds','er','es']}
assert (g28,g29,e28,e29,dr,ds,er,es)==tuple(DOM(r,p)for r,p in [(28,34),(29,35),(28,29),(29,30),(30,36),(31,37),(30,31),(31,32)])
assert all(free(v)=={1,26}for v in[G0,G1,ULT])
assert PW0==g['B'] and PW1==g['A']
assert normal(C0)==normal(C1)==normal(C2)==normal(C3)
assert normal(G0)==normal(G1)==normal(ULT)
# Read the expanded App and Well grammar directly. No App is an atomic placeholder.
class Read:
 def neg(self,j):a,b=pair(j);assert b==F;return a
 def iff(self,j):a,b=both(j);x,y=pair(a);assert pair(b)==(y,x);return x,y
 def q(self,j):v,b=pair(j,'Q');assert ts[v][0]=='NUM';return ts[v][1],b
 def atom(self,j,a,b):assert ts[j]==('R',num(a),num(b))
 def dom(self,j,r):p,b=self.q(j);assert p not in(1,r);a,b=pair(b);self.atom(a,1,p);self.atom(b,r,p)
 def alld(self,j):v,b=self.q(j);d,b=pair(b);self.dom(d,v);return v,b
 def exd(self,j):v,b=self.q(self.neg(j));d,b=both(self.neg(b));self.dom(d,v);return v,b
 def nb(self,j,x,y):
  a,b=both(j);p,a=self.q(a);q,b=self.q(b);assert p==q==4096 and p not in(x,y)
  u,v=self.iff(a);self.atom(u,x,p);self.atom(v,y,p)
  u,v=self.iff(b);self.atom(u,p,x);self.atom(v,p,y)
 def sing(self,j,x,s):v,b=self.alld(j);assert v not in(1,x,s);a,b=self.iff(b);self.atom(a,s,v);self.nb(b,v,x)
 def dbl(self,j,x,y,s):
  v,b=self.alld(j);assert v not in(1,x,y,s);a,b=self.iff(b);self.atom(a,s,v);a,b=pair(b);self.nb(self.neg(a),v,x);self.nb(b,v,y)
 def pair(self,j,x,y,p):
  s,j=self.exd(j);t,j=self.exd(j);assert s!=t and not({s,t}&{1,x,y,p})
  a,b=both(j);b,c=both(b);self.sing(a,x,s);self.dbl(b,x,y,t);self.dbl(c,s,t,p)
 def app(self,j,r,x,y):
  p,b=self.exd(j);assert p not in(1,r,x,y);a,b=both(b);self.atom(a,r,p);self.pair(b,x,y,p)
 def well(self,j,r,s):
  p,b=self.alld(j);x,b=self.alld(b);y,b=self.alld(b);assert len({1,r,s,p,x,y})==6
  a,b=pair(b);a,c=both(a);self.atom(a,r,p);self.pair(c,x,y,p);a,b=both(b);self.atom(a,s,x);self.atom(b,s,y)
 def filter(self,j,x,y):
  xx,b=self.alld(j);yy,b=self.alld(b);assert(xx,yy)==(x,y)
  out,condition=self.iff(b);src,negparam=both(condition);param=self.neg(negparam)
  self.app(out,30,x,y);self.app(src,26,x,y);self.app(param,28,x,y)
  return [out,src,param]
rd=Read();rd.well(PW0,28,29);rd.well(PW1,28,29);rd.well(W0,30,31);rd.well(W1,30,31)
apps0=rd.filter(F0,37,38);apps1=rd.filter(F1,32,33)
# Every semantic input is pinned; historical descriptions are not premises.
SEM=W/'lanes/equality-seed/full-q/concrete-interpretation'
for f,pin in g['data']['canonical']['sources'].items():assert sha(SEM/f)==pin
PINS={
 'complete':('native-gamma1-complete-linked-certificate.json','cdffe9ab1bae7c4ed37627ea87fe83989f5f13f9dc99fd86d0781210841886cb'),
 'outer':('native-gamma1-outer-certificate.json','1adead7f1b2b4402c538c696724afb45cc65808d11142bed522f50a3c1079da5'),
 'witness':('native-gamma1-witness-certificate.json','3207a62d995faea539c6c9e018ffdc7f41f2a4a8d5fc34b34fe1d9ed002bbb9d'),
 'filter':('native-gamma1-filter-certificate.json','db178943b94951b6b32ffeace3289eed760db0eae0588ff8dea404565eb50d1c')}
inputs={};docs={}
for key,(name,pin)in PINS.items():
 p=D/name;raw=p.read_bytes();assert len(raw)<3*1048576 and sha(p)==pin
 c=json.loads(raw);assert len(c['terms'])<50000
 inputs[key]={'path':str(p.relative_to(W)),'sha256':pin,'bytes':len(raw),'terms':len(c['terms'])};docs[key]=c
# Import reached source terms only; no native proof formula trees are expanded.
def reader(c):
 @lru_cache(None)
 def at(j):
  a=c['terms'][j]
  if a[0]=='NUM':return num(a[1])
  assert a[0]in('I','Q','R','E')and all(type(n)is int and 0<=n<j for n in a[1:])
  return mk(a[0],at(a[1]),at(a[2]))
 return at
positions={'clause_index':1,'original_gamma1':7178,'target_gamma1':825,'original_p0':8078,'target_p0':1836,'whole_p0_substitution':[31,26]}
sourcepins={'canonical_X0':g['PINS']['canonical'][1],'intermediate_U':g['PINS']['whole_u'][1],'field_intake':g['PINS']['fields'][1]}
def check_complete(c):
 at=reader(c)
 assert c['export']=='canonicalInputPGamma1ToIntermediate'
 assert c['source_positions']==positions and c['source_pins']==sourcepins
 assert {k:at(v)for k,v in c['definitions'].items()}==EXPECTED
 assert at(c['output'])==I(G0,ULT)
 assert at(c['proof'][c['endpoint']]['formula'])==I(G0,ULT)
 assert c['parent_pins']['witness']==PINS['witness'][1]and c['parent_pins']['filter']==PINS['filter'][1]
 return at
check_complete(docs['complete'])
subset={k:v for k,v in EXPECTED.items() if k not in ['wf0','wf1','g28','g29','e28','e29','dr','ds','er','es']}
for key,ant,con in [('outer',G0,G1),('witness',C0,C1),('filter',F0,F1)]:
 c=docs[key];at=reader(c)
 assert {k:at(v)for k,v in c['definitions'].items()}==subset
 r=c['templates'][-1];assert len(c['templates'])==98 and c['templates'][:97]==g['par']['templates']
 assert not r['parameters'] and not r['guards'] and at(r['output'])==I(ant,con)
 names={'outer':'canonicalInputPGamma1OuterParametersTo28_29','witness':'canonicalInputPGamma1InnerWitnessesTo30_31','filter':'canonicalInputPGamma1RetainedFilterToIntermediateFilter'}
 assert r['name']==names[key] and c['roots']==[names[key]]
 assert c['canonical_X0_pin']==sourcepins['canonical_X0'] and c['source_U_pin']==sourcepins['intermediate_U'] and c['field_intake_pin']==sourcepins['field_intake']

 assert all(c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]for a,b in r['disequalities'])
# Independently confirm exact reuse of the separate output-Well theorem.
op=W/'lanes/equality-seed/full-q-n-calculus/native-canonical-u-input-p-gamma5-well-certificate.json'
assert sha(op)=='efc3fc85bab02ec7bebf994323d16122f2e8fc50ac7f418cedf74dff7b7daeca'
oc=json.loads(op.read_bytes());assert reader(oc)(oc['templates'][-1]['output'])==I(W0,W1)
# Source-corruption controls do not replay or claim validity of any native proof.
neg=[]
for label,edit in [
 ('wrong original clause',lambda c:c['source_positions'].__setitem__('original_gamma1',7146)),
 ('wrong target clause',lambda c:c['source_positions'].__setitem__('target_gamma1',793)),
 ('missing parameter Well condition',lambda c:c['definitions'].__setitem__('PW0',c['definitions']['C0'])),
 ('swapped parameter-Well polarity',lambda c:c['definitions'].__setitem__('PW1',c['definitions']['PW0'])),
 ('unconditional target',lambda c:c.__setitem__('output',c['definitions']['ULT'])),
 ('wrong output witnesses',lambda c:c['definitions'].__setitem__('C1',c['definitions']['C0'])),
 ('unconverted filter',lambda c:c['definitions'].__setitem__('F1',c['definitions']['F0']))]:
 c=copy.deepcopy(docs['complete']);edit(c)
 try:check_complete(c)
 except(AssertionError,KeyError,ValueError,TypeError,IndexError):neg.append(label)
 else:raise AssertionError(('source corruption accepted',label))
# The expanded source-row App must not be accepted in the parameter slot.
try:rd.app(apps1[1],28,32,33)
except AssertionError:neg.append('source App substituted for parameter App')
else:raise AssertionError('wrong App operand accepted')

# Distinguish this clause from positive Gamma0 at the actual expanded source.
_,pos=g['all_d'](g['tg'][0],28);_,pos=g['all_d'](pos,29);_,pos=pair(pos)
_,pos=ed(pos,30);_,pos=ed(pos,31);_,pos=both(pos)
try:rd.filter(pos,32,33)
except AssertionError:neg.append('positive Gamma0 filter substituted for negated Gamma1 filter')
else:raise AssertionError('positive Gamma0 filter accepted')
assert time.monotonic()-START<25
out={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_GAMMA1_SOURCE_STATEMENT_PASS','reviewer_sha256':sha(Path(__file__)),'independent_reader_sha256':sha(BASE),'inputs':inputs,'source_pins':sourcepins,'positions':positions,'source_path_reconstructed':True,'full_P0_substitution_before_selection':True,'support32_to27_is_identity_on_P0':True,'exact_definitions_compared':list(EXPECTED),'free_labels':[1,26],'parameter_binders':[28,29],'same_output_witnesses':[30,31],'source_members':[37,38],'target_members':[32,33],'filter':'App(output30,x,y) iff App(source26,x,y) and NOT App(parameter28,x,y)','expanded_App_grammar_checks':6,'parameter_Well_direction':'intermediate PW1 -> canonical retained PW0, contravariant','output_Well_direction':'canonical retained W0 -> intermediate W1, covariant','domain_row_probe_changes':{'universal_contravariant':[[28,29,34],[29,30,35]],'existential_covariant':[[30,36,31],[31,37,32]]},'output_Well_exactly_matches_pinned_Gamma5_export':True,'negative_controls':neg,'seconds':time.monotonic()-START,'native_replay_performed':False,'scope':'Exact source and component statements only. Root independently audits linked consumption and native proof. No full P0/P/U/X0, literal-machine or kernel claim.','documentation_note':'All three components retain stale inherited meaning text about Nb100/Nb4096. The generation receipt also has a GAMMA0 status string, corrected in metadata-clarification.json. Exact roots, source positions, scopes, definitions and output statements correctly identify Gamma1.'}
p=Path(__file__).with_name('source-review.json');assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
print(json.dumps(out,indent=2))
