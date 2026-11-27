"""Independent complete finite C1 Gamma8 link replay after exact source recovery."""
from pathlib import Path
import ast,copy,hashlib,json,time
OWN=Path(__file__).resolve().parent
src=OWN/'check-c1-gamma8-suppliers-independent.py';assert hashlib.sha256(src.read_bytes()).hexdigest()=='10e141ce7cfd08c190f70d6b9db38e50803ce51b23f2661c2d5e1fa1c54a6e81'
exec(compile(src.read_text(encoding='utf-8-sig').split('\n# Native finite checks')[0],str(src)+'[source recovery only]','exec'))
LP='7602d843303294103fe5678704449c546234a79026c7f8c9dea084a1692fb02f';NOTE='1d9dcf1f6e18854a009db55c5651fafda6abe13ffed40fcd95cd11ea0cc6d177'
assert sha(E/'native-c1-gamma8-proof.txt')==NOTE
L=load(E/'native-c1-gamma8-linked-certificate.json',LP)
spec={'outer':(E/'native-c1-gamma8-outer-member-certificate.json',OP8),'app':(K/'native-c1-gamma2-app-certificate.json',SAP),'diag':(E/'native-c1-gamma8-inner-diagonal-app-certificate.json',DP8),'edge':(E/'native-c1-gamma8-inner-edge-app-certificate.json',EP8),'well_param':(K/'native-c1-gamma0-well_param-certificate.json','6e1a5605040f8910ceea26a2006cfd43ce51a28f0423f50dbd2d8fabccff2eff'),'well_B':(K/'native-c1-gamma2-well_param-certificate.json','5eaadfc9353c025cc7c557a46f2da6c9dbd754f2a4d324f3a6a008d6e19f6215'),'well_output':(K/'native-c1-gamma2-well_output-certificate.json','3c32b29cd589f8e6063d5f6adf090b004bd45e517279db2e645ec9859aada9a6'),'domains':(H/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
parents={k:load(p,pin)for k,(p,pin)in spec.items()}
rp=M/'check-native-library-q218.py';assert sha(rp)=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];verified={};summary={}
for key,c in parents.items():
 assert c['source_pin']==P['source_pin']and time.monotonic()-START<25
 assert not any(r['rule']in('HYP','SUBST','ALPHA','CODE_ALIAS_R00')for s in c['templates']for r in s['proof'])
 verified[key],_,_,_=replay(c);summary[key]={'templates':len(verified[key]),'rows':sum(len(s['proof'])for s in c['templates'])}
for key,name,goal in [('well_param','c1Gamma0CanonicalWell31_32ToOld',I(bf['WellA'],mf['WellA'])),('well_B','c1Gamma2CanonicalWell33_34ToOld',I(bf['WellB'],mf['WellB'])),('well_output','c1Gamma2OldWell35_36ToCanonical',I(mf['WellOutput'],bf['WellOutput']))]:
 s=verified[key][name];assert not s['parameters']and not s['guards']and import_(parents[key],s['output'])==goal
lr=OWN/'check-c1-gamma3-independent.py';f=next(n for n in ast.parse(lr.read_text()).body if isinstance(n,ast.FunctionDef)and n.name=='check_link');code=ast.unparse(f)
code=code.replace('Gamma3','Gamma8').replace('[9149, 8867, 7073, 6471]','[9149, 9047, 7073, 6881]').replace("[(29, 'AppSource'), (31, 'AppParameterA'), (33, 'AppParameterB'), (35, 'AppOutput')]","[(29, 'AppSource'), (35, 'AppOutput'), (31, 'AppParameterA'), (33, 'AppParameterB')]").replace('len(done) == 162','len(done) == 220').replace("c['endpoint'] == 161","c['endpoint'] == 219")
exec(compile(code,str(lr)+'[exact Gamma8 link contract]','exec'))
calls,gens=check_link(L);assert set(k for k,n,a in calls)==set(spec)
for k,want in [('app',{29,35}),('diag',{31}),('edge',{33}),('domains',set(range(31,40)))]:assert {ts[a[0]][1]for p,n,a in calls if p==k}==want
for k,n,a in calls:
 if k=='domains':assert ts[a[1]][1]==ts[a[0]][1]+1
assert [(n,[ts[v][1]for v in a])for k,n,a in calls if k=='ops'and n.startswith('neighborhoodProbe')]==[('neighborhoodProbe100To4096',[37,38]),('neighborhoodProbe4096To100',[37,38])]
assert {v for j,v,p in gens}==set(range(31,40))
negative=[]
def reject(c,label):
 try:check_link(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError(('accepted',label))
for mode in('source9','wrongpin','reverse','HYP','SUBST','selfMP','GENfuture','GENwrong','wrongWell','unpaidAlpha','edgeAsDiagonal','edgeCoordinate','NbReverse','NbCoordinate','domainCollision','diag5','diag40','edge5','edge40'):
 c=copy.deepcopy(L)
 def numid(n):
  v=next((i for i,t in enumerate(c['terms'])if t==['NUM',n]),None)
  if v is None:v=len(c['terms']);c['terms'].append(['NUM',n])
  return v
 if mode=='source9':c['source_P0_Gamma8']=[9149,9083,7073,6987]
 elif mode=='wrongpin':c['parent_pins']['diag']='0'*64
 elif mode=='reverse':c['output']=c['definitions']['OriginalOldGamma8']
 elif mode in('HYP','SUBST'):c['proof'][0]['rule']=mode
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GENfuture':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=220
 elif mode=='GENwrong':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=numid(29)
 elif mode=='wrongWell':next(r for r in c['proof']if r.get('parent')=='well_B')['parent']='well_param'
 elif mode=='unpaidAlpha':c['definitions']['OuterMemberAlignedOldGamma8']=c['definitions']['OriginalOldGamma8']
 elif mode=='edgeAsDiagonal':r=next(r for r in c['proof']if r.get('parent')=='edge');r['parent']='diag';r['export']='c1Gamma8InnerDiagonalAppRowToCanonical'
 elif mode=='edgeCoordinate':c['app_instances'][3]['row']=31
 elif mode=='NbReverse':r=next(r for r in c['proof']if r.get('export')=='neighborhoodProbe100To4096');r['export']='neighborhoodProbe4096To100'
 elif mode=='NbCoordinate':next(r for r in c['proof']if r.get('export')=='neighborhoodProbe100To4096')['args'].reverse()
 elif mode=='domainCollision':r=next(r for r in c['proof']if r.get('parent')=='domains');r['args'][1]=r['args'][0]
 else:key='diag'if mode.startswith('diag')else'edge';value=5 if mode.endswith('5')else 40;next(r for r in c['proof']if r.get('parent')==key)['args'][0]=numid(value)
 reject(c,mode)
review_path=W/'lanes/pra-lean/c1-gamma2-independent-review.txt';assert sha(review_path)=='85365e806e789cc0d95945ded3eb092dab9927c2dff32445d4d46651ea925083'
review_text=review_path.read_text()
for key in('app','well_B','well_output'):assert spec[key][1]in review_text
receipt=OWN/'c1-gamma8-suppliers-independent-check.json';assert sha(receipt)=='05b4dee7e2ce9bc8689fe27d529ac916650af9b5071e60b7a5fe9c8b7c33a084'
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C1_GAMMA8_NATIVE_AND_SOURCE_PASS','checker_sha256':sha(Path(__file__)),'certificate_sha256':LP,'note_sha256':NOTE,'supplier_review_sha256':sha(receipt),'parent_pins':{k:pin for k,(p,pin)in spec.items()},'native_parents':summary,'source_P0_Gamma8':[9149,9047,7073,6881],'link_rows':220,'GEN_rows':gens,'free_labels':[1,29],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact complete Gamma8 clause only; actual finite proofs replayed. No full P0/P/U/X0, runtime or Lean/kernel claim.'}
assert report['seconds']<25
out=OWN/'c1-gamma8-independent-check.json';out.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8',newline='\n');print(json.dumps(report));print('receipt_sha256',sha(out))
