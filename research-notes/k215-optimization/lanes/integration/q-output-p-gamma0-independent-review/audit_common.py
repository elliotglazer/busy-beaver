"""Independent output-Gamma0/1 source, native and consumption audit. No producer imports."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
W=Path(__file__).resolve().parents[3]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def audit(index,reviewer):
 START=time.monotonic();assert index in(0,1);out=reviewer.with_suffix('.json');assert not out.exists()
 BASE=W/'lanes/integration/q-parameter-well-review/review_parameter_well.py'
 assert sha(BASE)=='fa374c55eb4831e2abda73591a2b4258336acf48903fd86930ff27a7438d853b'
 text=BASE.read_text();cut='r=source_check(c);source_negatives=[]';assert text.count(cut)==1
 g={'__file__':str(BASE)};exec(compile(text.split(cut)[0],str(BASE),'exec'),g)
 ts,mk,num,I,Q,pair,both,ad,sub,free=[g[k]for k in['ts','mk','num','imp','quant','pair','both','all_d','replace_free','free']]
 F=g['F'];NEG=lambda a:I(a,F);AND=lambda a,b:NEG(I(a,NEG(b)));EX=lambda z,b:NEG(Q(z,NEG(b)))
 D=lambda r,p:Q(p,I(mk('R',num(1),num(p)),mk('R',num(r),num(p))))
 original,intermediate=(8354,1957)if index==0 else(8386,1989)
 P=g['new_f'][7];T=g['old_f'][7];assert P==g['at']('canonical',9292)and T==g['at']('fields',2923)
 cp,mp=g['p_parts'](P),g['p_parts'](T);assert cp[:2]==(33,34)and mp[:2]==(28,29)
 assert cp[-1]==g['at']('canonical',9286)and mp[-1]==g['at']('fields',2917)
 common=sub(cp[-1],33,28);assert sub(common,34,29)==common
 Z=g['conjuncts'](common)[index];A=g['conjuncts'](mp[-1])[index]
 assert Z==sub(g['at']('canonical',original),33,28)and A==g['at']('fields',intermediate)
 assert free(P)==free(T)=={1,31}and free(Z)==free(A)=={1,28}
 v,b=pair(Z,'Q');assert v==num(35);dc30,b=pair(sub(b,35,30));v,b=pair(b,'Q');assert v==num(36)
 Zp=Q(30,I(dc30,Q(31,sub(b,36,31))))
 dc30,b=ad(Zp,30);dc31,b=ad(b,31);PWc,Cc=pair(b)
 di30,b=ad(A,30);di31,b=ad(b,31);PWi,Ci=pair(b)
 def exbody(j,z):
  q,f=pair(j);assert f==F;v,b=pair(q,'Q');assert v==num(z);b,f=pair(b);assert f==F;return b
 dc32,b=both(sub(exbody(Cc,37),37,32));Ca=EX(32,AND(dc32,EX(33,sub(exbody(b,38),38,33))))
 dc32,b=both(exbody(Ca,32));dc33,payload_c=both(exbody(b,33));Wc,Fc=both(payload_c)
 di32,b=both(exbody(Ci,32));di33,payload_i=both(exbody(b,33));Wi,Fi=both(payload_i)
 Cm=EX(32,AND(dc32,EX(33,AND(dc33,payload_i))))
 assert [di30,di31,dc30,dc31,di32,di33,dc32,dc33]==[D(*p)for p in[(30,31),(31,32),(30,36),(31,37),(32,33),(33,34),(32,38),(33,39)]]
 grammar=W/'lanes/integration/q-gamma0-independent-source-review/review_source.py'
 assert sha(grammar)=='8bfb95310148c5bb82571c22681b2fcb1f99619e8bbb79f6ce0263ec5fcd0cf0'
 cls=[n for n in ast.parse(grammar.read_text()).body if isinstance(n,ast.ClassDef)and n.name=='Read'];assert len(cls)==1
 env=locals().copy();exec(compile(ast.Module(body=cls,type_ignores=[]),str(grammar),'exec'),env);rd=env['Read']()
 for f,r,s in[(PWi,30,31),(PWc,30,31),(Wi,32,33),(Wc,32,33)]:rd.well(f,r,s)
 def filter_check(f,x,y,polarity):
  xx,b=rd.alld(f);yy,b=rd.alld(b);assert(xx,yy)==(x,y)
  output,rhs=rd.iff(b);source,param=both(rhs)
  if polarity:param=rd.neg(param)
  rd.app(output,32,x,y);rd.app(source,28,x,y);rd.app(param,30,x,y)
  return output,source,param
 apps=[(filter_check(f,x,y,index),x,y)for f,x,y in[(Fi,34,35),(Fc,39,40)]]
 ip=W/'lanes/integration/q-canonical-output-p-intake/output-p-intake.json';IPIN='2be21faced617af54569fff9584de5d31241d98400f58a3d39c558d334b7f2aa';assert sha(ip)==IPIN
 intake=json.loads(ip.read_bytes());im=g['load_dag'](intake);assert im[intake['definitions'][f'gamma{index}_required']]==I(A,Z)
 names='A Z Zp Ci Cm Ca Cc PWi PWc Wi Wc Fi Fc payload_i payload_c di30 di31 dc30 dc31 di32 di33 dc32 dc33'.split();scope=locals();DEFS={k:scope[k]for k in names}
 PIN=[{'complete':'da472412620c6cd98e08e96f1f9965a6acc54069a521570ea6d633006813ef8e','outer':'6cb52127ba1919b8e2d7147bc414b69c401e8f442ebce6774a8224be1a178128','witness':'54d77148ac26ce2ad339b4431c0a493d01dd8c0495a7515e22da732723a7726a','parameter_well':'8927eec7fe5fd91916e23b1b7ad01d5d8cf36ffa0a74a76ee62e11029e871670','output_well':'ad7850ed06a1ef299fe8a83d5cade302a6dc32e81d4fda43b1e3c40171d829e0','filter':'49313ef6f4909bf19a70c16f0a3e8345fd64dab2b81d3469685aa1c083400aaa'},
 {'complete':'4c9238d372d671aa42f5f218f47d65e11d22e268833c1ac74da67f4bbc48ae6e','outer':'d7efb0fe555db0fcb92aa65f8549a61e1bac118cf2b68424d2f57e9e32cb7136','witness':'b5b5516ad4d6297fbf4724a907f5ed91799083055bdaa0894c30203da093920d','parameter_well':'ae62b14639775872574ac8366bcfdd06fbc62482dfab6611ea2f1f34143e5c5f','output_well':'2b0ec1e8571a4c2ded96017ebcd53ced2965d0e436394fb2ec81d7888258e07f','filter':'68b7308bbf439535b5c8ebb92c64ee5232641922a93071e9b3839dfc3bcccb64'}][index]
 PIN.update(domain='c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089',ops='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c')
 paths={k:f'lanes/integration/q-output-p-gamma{index}/native-output-gamma{index}-{k}-certificate.json'for k in PIN if k not in('complete','domain','ops')}
 paths.update(complete=f'lanes/integration/q-output-p-gamma{index}/native-output-gamma{index}-complete-linked-certificate.json',domain='lanes/q-machine/viable-alternative/native-domain-probe-schema-certificate.json',ops='lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json')
 docs={};inputs={}
 for k,path in paths.items():
  p=W/path;raw=p.read_bytes();assert len(raw)<3*1048576 and sha(p)==PIN[k];docs[k]=json.loads(raw);assert len(docs[k]['terms'])<50000
  inputs[k]={'path':path,'sha256':PIN[k],'bytes':len(raw),'terms':len(docs[k]['terms'])}
 POS={'clause_index':index,'canonical_output_P':9292,'intermediate_output_P':2923,'canonical_P0':9286,'intermediate_P0':2917,'original_canonical_clause':original,'intermediate_clause':intermediate,'ambient_substitution':[33,28],'support_substitution_identity':[34,29]}
 SP={'canonical_X0':g['PINS']['canonical'][1],'intermediate_U':g['PINS']['whole_u'][1],'field_intake':g['PINS']['fields'][1],'output_intake':IPIN}
 c=docs['complete'];cm=g['load_dag'](c);assert {k:cm[v]for k,v in c['definitions'].items()}==DEFS
 EXPECT={'outer':I(Zp,Z),'witness':I(Ca,Cc),'parameter_well':I(PWc,PWi),'output_well':I(Wi,Wc),'filter':I(Fi,Fc)}
 for k,expected in EXPECT.items():
  q=docs[k];qm=g['load_dag'](q);assert q['templates'][:97]==docs['ops']['templates']and q['terms'][:len(docs['ops']['terms'])]==docs['ops']['terms']
  assert len(q['templates'])==98 and {n:qm[v]for n,v in q['definitions'].items()}==DEFS
  r=q['templates'][-1];assert not r['parameters']and not r['guards']and qm[r['output']]==expected
  assert q['source_positions']==POS and q['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
  assert all(q['terms'][a][0]==q['terms'][b][0]=='NUM'and q['terms'][a][1]!=q['terms'][b][1]for a,b in r['disequalities'])
 # Native setup from inspected independent checker; no candidate producer code runs.
 checker=g['PINS']['checker'][0];body=[]
 for st in ast.parse(checker.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  body.append(st)
 env={'__file__':str(checker)};exec(compile(ast.Module(body=body,type_ignores=[]),str(checker),'exec'),env);replay=env['ns']['replay']
 proved={};metrics={}
 for k,q in docs.items():
  if k=='complete':continue
  tick=time.monotonic();done,sz,dp,ct=replay(q);assert not ct.get('CODE_ALIAS_R00',0);proved[k]=done
  metrics[k]={'seconds':time.monotonic()-tick,'templates':len(done),'rows':sum(len(s['proof'])for s in q['templates'])}
  assert time.monotonic()-START<20
 allowed={k:{docs[k]['roots'][0]}for k in EXPECT};allowed.update(domain={'domainFreshToProbe2','domainProbe2ToFresh'},ops={'composition','k','nativeS','distribution'})
 guardcount=0
 def call(k,name,args):
  nonlocal guardcount
  assert name in allowed[k];q=docs[k];r=proved[k][name];assert len(args)==len(r['parameters'])and not r['guards'];mapping=dict(zip(r['parameters'],args))
  @lru_cache(None)
  def visit(j):
   if j in mapping:return mapping[j]
   t=q['terms'][j];assert t[0]in('NUM','I','Q','R','E')
   return mk(*t)if t[0]=='NUM'else mk(t[0],visit(t[1]),visit(t[2]))
  for a,b in r['disequalities']:
   a,b=ts[visit(a)],ts[visit(b)];assert a[0]==b[0]=='NUM'and a[1]!=b[1];guardcount+=1
  return visit(r['output'])
 def verify(q):
  assert q['format']==f'complete-canonical-output-p-gamma{index}-linked-v1'and q['export']==f'intermediateOutputPGamma{index}ToCanonical'
  assert q['source_pins']==SP and q['source_positions']==POS
  assert q['parent_pins']=={k:PIN[k]for k in proved}and q['parent_files']=={k:paths[k]for k in proved}
  qm=g['load_dag'](q);assert not any(t[0]=='VAR'for t in q['terms'])and {n:qm[v]for n,v in q['definitions'].items()}==DEFS
  vals=[];deps=[];calls={};gens=[]
  for j,row in enumerate(q['proof']):
   rule,args=row['rule'],row['args'];assert type(row['formula'])is int and 0<=row['formula']<len(qm)
   if rule=='CALL':
    assert all(type(v)is int and 0<=v<len(qm)for v in args);v=call(row['parent'],row['export'],[qm[a]for a in args]);deps.append([]);calls[j]=(row['parent'],row['export'])
   elif rule=='MP':
    assert len(args)==2 and all(type(v)is int and 0<=v<j for v in args);x,v=pair(vals[args[0]]);assert x==vals[args[1]];deps.append(args)
   else:
    assert rule=='GEN'and len(args)==2;z,p=args;assert type(z)is int and 0<=z<len(qm)and type(p)is int and 0<=p<j and ts[qm[z]][0]=='NUM'
    v=mk('Q',qm[z],vals[p]);deps.append([p]);gens.append(ts[qm[z]][1])
   assert v==qm[row['formula']];vals.append(v)
  assert q['endpoint']==len(vals)-1 and vals[-1]==qm[q['output']]==I(A,Z)
  reached=set();todo=[q['endpoint']]
  while todo:
   j=todo.pop()
   if j not in reached:reached.add(j);todo.extend(deps[j])
  assert reached==set(range(len(vals)))and {calls[j][0]for j in reached if j in calls}==set(proved)
  return reached,{calls[j]for j in reached if j in calls},gens
 reached,used,gens=verify(c);positive_guards=guardcount
 closure=set();prim=Counter()
 def reach(k,name,j):
  if(k,name,j)in closure:return
  closure.add((k,name,j));r=proved[k][name]['proof'][j];rule,a=r['rule'],r['args']
  if rule=='CALL':reach(k,a[0],proved[k][a[0]]['endpoint'])
  elif rule=='MP':
   for p in a:reach(k,name,p)
  elif rule=='GEN':reach(k,name,a[1])
  else:prim[rule]+=1
 for k,n in used:reach(k,n,proved[k][n]['endpoint'])
 assert not(set(prim)-{'R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218'})
 negative=[]
 def fails(label,fn):
  try:fn()
  except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
  else:raise AssertionError(('accepted corruption',label))
 def reject(label,edit):
  q=copy.deepcopy(c);edit(q);fails(label,lambda:verify(q))
 reject('wrong source clause',lambda q:q['source_positions'].__setitem__('clause_index',1-index))
 reject('forged parent',lambda q:q['parent_pins'].__setitem__('filter','0'*64))
 reject('missing input Well',lambda q:q['definitions'].__setitem__('PWi',q['definitions']['Wi']))
 reject('reversed witness endpoint',lambda q:q['definitions'].__setitem__('Cc',q['definitions']['Ca']))
 reject('unconditional target',lambda q:q.__setitem__('output',q['definitions']['Z']))
 reject('unproved substitution',lambda q:q['proof'][0].__setitem__('rule','SUBST'))
 mi=next(i for i,r in enumerate(c['proof'])if r['rule']=='MP');gi=next(i for i,r in enumerate(c['proof'])if r['rule']=='GEN')
 reject('reversed MP',lambda q:q['proof'][mi]['args'].reverse())
 reject('future MP premise',lambda q:q['proof'][mi]['args'].__setitem__(0,mi))
 reject('future GEN premise',lambda q:q['proof'][gi]['args'].__setitem__(1,gi))
 reject('missing filter',lambda q:q['definitions'].__setitem__('Fi',q['definitions']['Wi']))
 for k in ['outer','filter']:
  bad=copy.deepcopy(docs[k]);bad['templates'][-1]['disequalities'].pop(0);fails(k+' actual native guard deletion',lambda q=bad:replay(q))
 for f,x,y in[(Fi,34,35),(Fc,39,40)]:fails('wrong filter polarity at '+str((x,y)),lambda f=f,x=x,y=y:filter_check(f,x,y,1-index))
 for (a,x,y)in apps:fails('source row used as parameter at '+str((x,y)),lambda a=a,x=x,y=y:rd.app(a[1],30,x,y))
 assert time.monotonic()-START<25
 for k,p in paths.items():assert sha(W/p)==PIN[k]
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':f'INDEPENDENT_OUTPUT_GAMMA{index}_SOURCE_NATIVE_CONSUMPTION_PASS','reviewer_sha256':sha(reviewer),'shared_reviewer_sha256':sha(Path(__file__)),'source_reader_sha256':sha(BASE),'grammar_sha256':sha(grammar),'native_checker_sha256':sha(checker),'inputs':inputs,'source_positions':POS,'source_pins':SP,'export':c['export'],'free_labels':[1,28],'parameter_binders':[30,31],'shared_output_witnesses':[32,33],'source_members':[34,35],'canonical_members':[39,40],'filter_polarity':'positive'if index==0 else'negated parameter App','full_source_ancestry_checked':True,'expanded_App_checks':6,'full_Well_checks':4,'definitions_checked':names,'native_replay_metrics':metrics,'positive_literal_guard_checks':positive_guards,'reachable_linked_rows':len(reached),'linked_rows':len(c['proof']),'reachable_native_rows':len(closure),'reachable_native_primitives':dict(prim),'closed_GEN_labels':gens,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':f'Only exact output-P Gamma{index} implication. No complete P0/P/U/X0, intended-theory calibration, machine or kernel result. No candidate producer/helper/checker imported.'}
 out.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
 print(json.dumps({k:report[k]for k in['status','reviewer_sha256','shared_reviewer_sha256','export','linked_rows','reachable_native_rows','positive_literal_guard_checks','negative_controls','seconds']},indent=2));print('receipt_sha256',sha(out))
