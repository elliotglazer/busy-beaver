"""Independent exact deep reverse Gamma7 audit from accepted Gamma6 reader.
Only pinned independent reader code is reused; no producer is executed.
"""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import hashlib,json,copy,time
OWN=Path(__file__).resolve().parent;CHECKER=Path(__file__).resolve();TOTALSTART=time.monotonic()
ref=OWN.parent/'q-machine/viable-alternative/review_deep_reverse_u_ps_gamma6.py';REFPIN='a212f02a56157c6338507b8ab4b45a6ac8acde7a410e2c8d4872893b8f882b10'
assert hashlib.sha256(ref.read_bytes()).hexdigest()==REFPIN
src=ref.read_text().split('negative=[]')[0]
changes=[('Gamma6','Gamma7'),('gamma6','gamma7'),('4ab04b8278f316793b5ab1de39ba03677b56dadd678efa537e66ec5a2f20bdd7','7c3fb0de51ba8dbcf5d973e1e0afdad4656250a801ad340a9dc85a46a6238bf2'),('0795123429890d00f75b5138773d743d79180565f340ea4cb828c7a8264f870b','e5a709d7f991614cbaa8678c0f17ad4dbf6aa95623b308608658cd6bc69a1f69'),('312bf308974f4c9aafe0fce07761d512b782d5e46a022d537b49bd053a298d6d','c008ed98db7db54934048e281543519a3db6bc29583c1d99435cea5a8500f4ee'),("M/'native-u-ps-gamma7-outer", "H/'native-u-ps-gamma7-outer"),("M/'native-u-ps-gamma7-diagonal", "H/'native-u-ps-gamma7-diagonal"),("M/'native-u-ps-gamma7-reverse", "H/'native-u-ps-gamma7-reverse"),('native-u-ps-gamma7-well','native-u-ps-gamma6-well'),('11894','11934'),('6941','7015'),('nthconj(newp0,6)','nthconj(newp0,7)'),('nthconj(oldp0,6)','nthconj(oldp0,7)'),('nthconj(common,6)','nthconj(common,7)'),('App(param,6,6)','App(param,7,7)'),('App(param,32,32)','App(param,33,33)'),('happ(param,x,x,ddd)','happ(param,y,y,ddd)'),('6909','6983'),('11862','11902'),('App(12,6,6)','App(12,7,7)'),('happ(28,32,32,15)','happ(28,33,33,15)'),('{1,28,32}','{1,28,33}'),('App(28,32,32)','App(28,33,33)'),('App28_32_32','App28_33_33'),('[[12,28],[6,32]]','[[12,28],[7,33]]'),('12540','12949')]
for old,new in changes:
 assert old in src,old
 src=src.replace(old,new)
env={'__file__':str(ref)};exec(compile(src,str(ref)+'[Gamma7 exact adaptation]','exec'),env)
globals().update({k:v for k,v in env.items()if k not in('__file__','__builtins__','OWN','CHECKER')})
NOTE='1f230a1ae3a656346cf3036911087fc671aa3688870ff5bd6baf39c197708dea'
assert hashlib.sha256((H/'native-u-ps-gamma7-reverse-linked-proof.txt').read_bytes()).hexdigest()==NOTE
# Bind the U roots to their genuine enclosing same-witness payloads too.
j=import_(X,X['roots']['X0Constant_X17'])
for z in(19,20,21):_,j=ad(j,z)
for _ in range(5):_,j=im(j)
_,j=both(ex(j,22));_,j=both(ex(j,23));_,j=both(j);_,j=both(j);actualU,_=both(j);assert actualU==import_(X,13199)
os=next(s for s in O['templates']if s['name']=='c2Coordinates_emptySourceHasTypedUConstantMapWitnessFixed')
_,j=im(import_(O,os['output']));_,j=both(ex(j,22));payload,_=both(ex(j,23));_,j=both(payload);_,j=both(j);_,j=both(j);oldU,_=both(j);assert oldU==import_(O,18676)
# Genuine source diagonalization repeats coordinate two. This compares formulas;
# only the replayed native diagonal children justify their proof conversions.
assert import_(O,6585)==App(12,6,7)
assert safe(import_(O,6585),6,7)==import_(O,6983)==App(12,7,7)
assert import_(X,10931)==happ(28,32,33,15)
assert safe(import_(X,10931),32,33)==import_(X,11902)==happ(28,33,33,15)
assert import_(X,11902)!=happ(28,32,32,15)
wp=parents['well_param'];s=next(s for s in wp['templates']if s['name']=='oldWell28Support29ToActual10037')
assert not s['parameters']and not s['guards']and import_(wp,s['output'])==I(Well(28,29),hw(28,29,11))and import_(X,10037)==hw(28,29,11)
# Exact genuinely symbolic shared-App interface. Both forbidden binder labels
# must remain in each root's guards; numerical consumer checks come afterwards.
ac=parents['app'];ROW=ac['row_parameter']if 'row_parameter'in ac else ac['definitions']['row_parameter']
assert ac['terms'][ROW]==['VAR','gamma2App','row']
for s in ac['templates'][97:]:
 assert s['parameters']==[ROW]and not s['guards'];forbidden=[]
 for x,y in s['disequalities']:
  if ROW in(x,y):v=y if x==ROW else x;assert ac['terms'][v][0]=='NUM';forbidden.append(ac['terms'][v][1])
  else:assert ac['terms'][x][0]==ac['terms'][y][0]=='NUM'and ac['terms'][x][1]!=ac['terms'][y][1]
 assert sorted(forbidden)==[5,34]
 for row in(26,30):
  goal=I(App(row,32,33),happ(row,32,33,15))if s['name']=='gamma2AppRowToCanonical'else I(happ(row,32,33,15),App(row,32,33))
  assert import_(ac,s['output'],[(ROW,N(row))])==goal
# Both directions of domain schema have the exact five symbolic restrictions.
dc=parents['domains']
for name in('domainProbe2ToFresh','domainFreshToProbe2'):
 s=next(s for s in dc['templates']if s['name']==name);rr,kk=s['parameters'];assert not s['guards']
 pairs={frozenset((tuple(dc['terms'][a]),tuple(dc['terms'][b])))for a,b in s['disequalities']}
 varr=tuple(dc['terms'][rr]);vark=tuple(dc['terms'][kk]);assert pairs=={frozenset(x)for x in[(('NUM',1),('NUM',2)),(('NUM',1),vark),(('NUM',2),varr),(('NUM',2),vark),(varr,vark)]}
 for row in range(28,34):
  actual=Q(row+1,I(R(1,row+1),R(row,row+1)));old=D(row)
  assert import_(dc,s['output'],[(rr,N(row)),(kk,N(row+1))])==(I(old,actual)if name=='domainProbe2ToFresh'else I(actual,old))
assert {ts[a[0]][1]for k,n,a in calls if k=='domains'}==set(range(28,34))
assert all(ts[a[1]][1]==ts[a[0]][1]+1 for k,n,a in calls if k=='domains')
# Both diagonal directions, opposite parameter/output Well variances, and both
# exact shared-App row instances are actually consumed by the124-row proof.
assert {n for k,n,a in calls if k=='diagonal'}==set(parents['diagonal']['roots'])
assert {ts[a[0]][1]for k,n,a in calls if k=='app'}=={26,30}
negative=[]
def reject(c,label,fn):
 assert time.monotonic()-TOTALSTART<25
 try:fn(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for alias,index in [('outer',97),('diagonal',97),('diagonal',98)]:
 for mode in('guard_first','guard_mid','guard_last','HYP','SUBST','selfMP','GENwrong'):
  c=copy.deepcopy(parents[alias]);s=c['templates'][index]
  if mode.startswith('guard'):pos={'guard_first':0,'guard_mid':len(s['disequalities'])//2,'guard_last':len(s['disequalities'])-1}[mode];del s['disequalities'][pos]
  elif mode in('HYP','SUBST'):s['proof'][0]['rule']=mode
  elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
  else:
   v=next((j for j,t in enumerate(c['terms'])if t==['NUM',26]),None)
   if v is None:v=len(c['terms']);c['terms'].append(['NUM',26])
   next(r for r in s['proof']if r['rule']=='GEN')['args'][0]=v
  reject(c,alias+str(index)+'_'+mode,replay)
for index in(97,98):
 for label in(5,34):
  c=copy.deepcopy(ac);s=c['templates'][index];j=next(j for j,p in enumerate(s['disequalities'])if ROW in p and any(c['terms'][v]==['NUM',label]for v in p));del s['disequalities'][j];reject(c,'app'+str(index)+'_missing'+str(label),replay)
for mode in('wrong_pin','first_coordinate_clause','reverse','HYP','SUBST','selfimport','selfMP','GENforward','GENwrong','diagonal_reverse','wrongWell','wrongApp','wrongDomain','shallow','blanket'):
 c=copy.deepcopy(L)
 if mode=='wrong_pin':c['parent_pins']['outer']='0'*64
 elif mode=='first_coordinate_clause':c['actual_PS_P0_Gamma7'][2]=11894
 elif mode=='reverse':c['output']=c['definitions']['ActualGamma7']
 elif mode in('HYP','SUBST'):c['proof'][0]['rule']=mode
 elif mode=='selfimport':c['proof'][0]['parent']='self'
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GENforward':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=len(c['proof'])
 elif mode=='GENwrong':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=next(j for j,t in enumerate(c['terms'])if t==['NUM',26])
 elif mode=='diagonal_reverse':
  r=next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='diagonal');r['export']='uPSGamma7DiagonalAppActualToOld'if r['export']=='uPSGamma7DiagonalAppOldToActual'else'uPSGamma7DiagonalAppOldToActual'
 elif mode=='wrongWell':next(r for r in c['proof']if r.get('parent')=='well_param')['parent']='well_output'
 elif mode=='wrongApp':next(r for r in c['proof']if r.get('parent')=='app')['args'][0]=next(j for j,t in enumerate(c['terms'])if t==['NUM',28])
 elif mode=='wrongDomain':r=next(r for r in c['proof']if r.get('parent')=='domains');r['args'][1]=r['args'][0]
 elif mode=='shallow':c['actual_PS_P0_Gamma7']=[11490,11484,11188]
 else:c['definitions']['AllOuterMemberAlignedOldGamma7']=c['definitions']['OriginalOldGamma7At26']
 reject(c,'link_'+mode,check_link)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_DEEP_REVERSE_U_PS_GAMMA7_PASS','certificate_sha256':LP,'note_sha256':NOTE,'checker_sha256':hashlib.sha256(CHECKER.read_bytes()).hexdigest(),'adapted_independent_gamma6_reader_sha256':REFPIN,'parent_pins':{k:h for k,(p,h)in spec.items()},'source_sha256':XP,'old_witness_sha256':WP,'native_parent_replays':parent_summary,'actual_U_PS_P0_Gamma7':[13199,12236,12230,11934],'old_U_PS_P0_Gamma7':[18676,7436,7385,7015],'whole_capture_safe_common_input':True,'free_labels':[1,26],'diagonal_source_ids':[6983,11902],'diagonal_coordinate':'second: old7,7 / actual33,33','diagonal_sources_by_literal_substitution':[6585,10931],'scoped_Filter_member_change_only':True,'old_Well_binders6_7_preserved':True,'symbolic_App_forbidden_labels':[5,34],'actual_App_rows':[26,30],'domain_rows':list(range(28,34)),'linked_rows':len(L['proof']),'GEN_rows':gens,'negative_controls':negative,'seconds':time.monotonic()-TOTALSTART,'scope':'Exact reverse deep input PS Gamma7 only, including two new native children. No full P0/P/U, outer P alpha, outputPT, X0, resource bound or kernel claim.'}
assert report['seconds']<25
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with(OWN/'deep-reverse-gamma7-independent-check.json').open('xb')as f:f.write(raw)
print(json.dumps(report,indent=2))
