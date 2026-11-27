"""Build one exact output-P guard with a paid native alpha construction."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,copy,hashlib,json,sys,time,traceback
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
E=W/'lanes/equality-seed/full-q-n-calculus';M=W/'lanes/logical-basis/bb195-metatheory'
MODE=sys.argv[1];assert MODE in('well','subset')
OUT=HERE/f'native-output-p-{MODE}-certificate.json';REC=HERE/f'{MODE}-generation.json';assert not OUT.exists()and not REC.exists()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
report={'utc':datetime.now(timezone.utc).isoformat(),'mode':MODE,'producer_sha256':sha(Path(__file__))}
def budget():assert time.monotonic()-START<24,'bounded guard production deadline'
try:
 INTAKE=W/'lanes/integration/q-canonical-output-p-intake/output-p-intake.json'
 assert sha(INTAKE)=='2be21faced617af54569fff9584de5d31241d98400f58a3d39c558d334b7f2aa'
 SR=W/'lanes/integration/q-canonical-output-p-intake/intake.py'
 assert sha(SR)=='309b3cc393188cd2d3c43863f15312f134a8996010a79871dff97ec7412dff2f'
 # This inspected source-only prefix reconstructs actual C1/U/output-P fields,
 # independently substitutes the selected binders, and parses every Gamma.
 setup=[]
 for st in ast.parse(SR.read_text(encoding='utf-8-sig')).body:
  if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='npool'for t in st.targets):break
  setup.append(st)
 s={'__file__':str(SR)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(SR),'exec'),s)
 sd=json.loads(INTAKE.read_bytes());get=s['reader'](sd)
 SA,SB=(s['CW'],s['IW'])if MODE=='well'else(s['CS'],s['IS'])
 assert get(sd['definitions'][MODE+'_contravariant_required'])==s['I'](SA,SB)
 assert s['C']==s['cx'](9292)and s['A']==s['cf'](2923)
 assert s['g']['path']==sd['canonical_C1_to_U_path']and not s['g']['captures']
 labels={1,28,29}if MODE=='well'else{1,28,31}
 assert s['free'](SA)==s['free'](SB)==labels
 original,target=(5288,542)if MODE=='well'else(8325,1928)
 assert SA==s['sub'](s['sub'](s['cx'](original),33,28),34,29)and SB==s['cf'](target)
 # Convert the independently recovered source DAG to generator ASTs. Numeric
 # labels remain literal; this conversion does not justify any inference.
 @lru_cache(None)
 def tree(j):
  t=s['ts'][j]
  if t[0]=='NUM':assert j==s['F'];return('F',)
  if t[0]=='R':return('R',s['ts'][t[1]][1],s['ts'][t[2]][1])
  if t[0]=='I':return('I',tree(t[1]),tree(t[2]))
  assert t[0]=='Q';return('Q',s['ts'][t[1]][1],tree(t[2]))
 A,B=tree(SA),tree(SB)
 SEED=E/'build_native_canonical_u_input_p_gamma5_outer.py';assert sha(SEED)=='b0d0d563f1859a16d02c91278b51c6a9fdec601ad69f34e8fb83bddfc5c84fca'
 code=SEED.read_text();cut='\nstart=time.monotonic();out=None;error=None';assert code.count(cut)==1
 g={'__file__':str(SEED)};exec(compile(code.split(cut)[0],str(SEED),'exec'),g);g['start']=START
 assert A==g['subst'](g['subst'](g['parse'](g['x'],original),33,28),34,29)and B==g['parse'](g['d'],target)
 assert g['fv'](A)==g['fv'](B)==labels
 oldT,oldnode=g['T'],g['node']
 def cappedT(*a):
  budget();assert len(g['terms'])<50000;return oldT(*a)
 def cappednode(*a):
  budget();assert len(g['nodes'])<50000;return oldnode(*a)
 g['T'],g['node']=cappedT,cappednode
 proof=g['align_one'](A,B);output=g['I'](g['enc'](A),g['enc'](B));assert g['nodes'][proof][2]==output and not g['nodes'][proof][3]
 title='Well'if MODE=='well'else'Subset';name=f'canonicalOutputPRetainedCanonical{title}ToIntermediate{title}{target}'
 root=g['export'](name,(),proof,[list(x)for x in sorted(g['required'](proof))])
 defA='RetainedCanonical'+title;defB='Intermediate'+title+str(target)
 definitions={defA:g['enc'](A),defB:g['enc'](B),'OriginalCanonical'+title+str(original):g['enc'](tree(s['cx'](original))),'CanonicalOutputP9292':g['enc'](tree(s['C'])),'IntermediateOutputP2923':g['enc'](tree(s['A']))}
 cert={**g['base'],'format':f'native-canonical-output-p-{MODE}-v1','templates':g['prefix']['templates']+[root],'roots':[name],'definitions':definitions,'source_positions':{'canonical_output_p':9292,'intermediate_output_p':2923,'canonical_guard':original,'intermediate_guard':target,'selected_substitutions':[[33,28],[34,29]],'free_labels':sorted(labels)},'canonical_X0_pin':g['XPIN'],'source_U_pin':g['UPIN'],'field_intake_pin':g['DPIN'],'output_p_intake_sha256':sha(INTAKE),'parent_certificate_sha256':g['PIN'],'meaning':f'Exact contravariant {title} guard for canonical output-P: S(S(canonical{title}{original},33,28),34,29) implies intermediate{title}{target}. All domains, full Pair/Nb syntax and literal free labels are retained. This direction has its own native derivation.','scope':f'Only the exact canonical output-P {title} guard. No complete output-P, P0, U, X0, literal-machine or kernel theorem.'}
 assert len(cert['terms'])<50000
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
 with OUT.open('xb')as f:f.write(raw)
 saved=json.loads(OUT.read_bytes());assert saved['templates'][:97]==g['prefix']['templates']and saved['terms'][:len(g['prefix']['terms'])]==g['prefix']['terms']
 assert not root['parameters']and not root['guards']
 assert all(saved['terms'][x][0]==saved['terms'][y][0]=='NUM'and saved['terms'][x][1]!=saved['terms'][y][1]for x,y in root['disequalities'])
 CHECKER=M/'check-native-library-q218.py';assert sha(CHECKER)=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
 setup=[]
 for st in ast.parse(CHECKER.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  setup.append(st)
 env={'__file__':str(CHECKER)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(CHECKER),'exec'),env);replay=env['ns']['replay']
 t=time.monotonic();parent_done,_,_,_=replay(g['prefix']);done,sizes,depths,counts=replay(saved);replay_seconds=time.monotonic()-t
 assert len(parent_done)==97 and len(done)==98 and not counts.get('CODE_ALIAS_R00',0)
 seen=set();todo=[(name,root['endpoint'])]
 while todo:
  owner,j=todo.pop()
  if(owner,j)in seen:continue
  seen.add((owner,j));r=done[owner]['proof'][j]
  if r['rule']=='CALL':n=r['args'][0];todo.append((n,done[n]['endpoint']))
  elif r['rule']=='MP':todo.extend((owner,k)for k in r['args'])
  elif r['rule']=='GEN':todo.append((owner,r['args'][1]))
 assert sum(owner==name for owner,j in seen)==len(root['proof'])
 negative=[]
 def reject(label,edit):
  budget();bad=copy.deepcopy(saved);edit(bad)
  try:replay(bad)
  except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
  else:raise AssertionError('native corruption accepted: '+label)
 reject('first required native guard deleted',lambda c:c['templates'][-1]['disequalities'].pop(0))
 reject('last required native guard deleted',lambda c:c['templates'][-1]['disequalities'].pop())
 reject('unconditional target overclaim',lambda c:c['templates'][-1].__setitem__('output',c['definitions'][defB]))
 def reverse(c):
  term=c['terms'][c['templates'][-1]['output']];c['terms'].append(['I',term[2],term[1]]);c['templates'][-1]['output']=len(c['terms'])-1
 reject('unproved reverse endpoint',reverse)
 reject('invented raw SUBST rule',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','SUBST'))
 mi=next(i for i,r in enumerate(root['proof'])if r['rule']=='MP')
 reject('future MP premise',lambda c:c['templates'][-1]['proof'][mi]['args'].__setitem__(0,mi))
 # Real binder mutation in the source DAG must fail full source/grammar checks.
 def shape(j):
  assert s['free'](j)==labels
  rd=s['TraceRead']()
  if MODE=='well':rd.well(j,28,29)
  else:
   x,z=rd.alld(j);y,z=rd.alld(z);aa,bb=s['pair'](z);assert (x,y)==(30,4097);rd.app(aa,28,x,y);rd.app(bb,31,x,y)
 v,body=s['qr'](SB)
 if MODE=='well':bad=s['Q'](28,body)
 else:
  dom,inner=s['pair'](body);w,innerbody=s['qr'](inner);assert w==4097;bad=s['Q'](v,s['I'](dom,s['Q'](31,innerbody)))
 try:shape(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append('capture-prone binder mutation')
 else:raise AssertionError('capture-prone source accepted')
 shape(SB);budget()
 report.update(status='EXACT_OUTPUT_P_GUARD_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW',certificate=OUT.name,certificate_sha256=hashlib.sha256(raw).hexdigest(),export=name,bytes=len(raw),terms=len(cert['terms']),root_rows=len(root['proof']),reachable_root_rows=len(root['proof']),reachable_dependency_rows=len(seen),guards=len(root['disequalities']),free_labels=sorted(labels),parent_templates_replayed=len(parent_done),candidate_templates_replayed=len(done),parent_certificate_sha256=g['PIN'],output_p_intake_sha256=sha(INTAKE),source_intake_script_sha256=sha(SR),native_checker_sha256=sha(CHECKER),negative_controls=negative,alignment_steps=dict(g['steps']),replay_seconds=replay_seconds,seconds=time.monotonic()-START,scope=cert['scope'])
except Exception as err:
 report.update(status='BOUNDED_STOP_NOT_ACCEPTED',error=repr(err),traceback=traceback.format_exc(limit=5),seconds=time.monotonic()-START,candidate_saved=OUT.exists())
with REC.open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps(report,indent=2))
