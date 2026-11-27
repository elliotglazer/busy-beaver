"""Independent source/native audit of the two selected Gamma5 object binders."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';START=time.monotonic()
p=H/'check-canonical-input-p-gamma4-independent.py';SR='5846e3e299af4b27619a829d8334564d6d13dbbd132bc143519bf03569183bed';assert hashlib.sha256(p.read_bytes()).hexdigest()==SR
text=p.read_text(encoding='utf-8-sig');marker='\nA=clauses(common)[4]';assert text.count(marker)==1;e={'__file__':str(p)};exec(compile(text.split(marker)[0],str(p),'exec'),e)
ts=e['ts'];mk=e['mk'];N=e['N'];I=e['I'];Q=e['Q'];F=e['F'];imp=e['imp'];both=e['both'];ad=e['ad'];ex=e['ex'];fv=e['fv'];it=e['it'];local=e['local'];load=e['load'];X=e['X'];old=e['old'];new=e['new'];sub=e['sub'];cp=e['cp'];mparts=e['mparts'];common=e['common'];clauses=e['clauses'];UP=e['UP'];DP=e['DP'];XP=e['XP'];D=e['D']
A=clauses(common)[5];ultimate=clauses(mparts[-1])[5]
assert clauses(cp[-1])[5]==it(X,7537)and ultimate==it(D,1295)
assert A==sub(it(X,7537),31,26)and ts[A][:2]==('Q',N(33))and fv(A)==fv(ultimate)=={1,26}
first=sub(ts[A][2],33,28);guard,rest=imp(first);assert ts[rest][:2]==('Q',N(34))
second=sub(ts[rest][2],34,29);B=Q(28,I(guard,Q(29,second)))
R=lambda a,b:mk('R',N(a),N(b));Db=lambda r,k:Q(k,I(R(1,k),R(r,k)))
assert guard==Db(28,34);guard2,tail=imp(second);assert guard2==Db(29,35)
assert B!=ultimate and fv(B)=={1,26}
# The selected inner object34 is distinct from the separate outer domain's probe34.
assert ts[guard][:2]==('Q',N(34))and ts[guard2][:2]==('Q',N(35))
assert tail==sub(sub(imp(ts[imp(ts[A][2])[1]][2])[1],33,28),34,29)
@lru_cache(None)
def uniform(j):
 t=ts[j]
 if t[0]=='NUM':return N({33:28,34:29}.get(t[1],t[1]))
 return mk(t[0],uniform(t[1]),uniform(t[2]))
assert uniform(A)!=B
LP='1fdd656f6f6652ab7b0b51e270acfbb82ea42ff20d33d602ad87ceb3cf00d738';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
C=load(E/'native-canonical-u-input-p-gamma5-outer-certificate.json',LP);parent=load(K/'native-neighborhood-probe-change-certificate.json',PP)
expected={'CanonicalCommonGamma5':A,'OuterAlignedGamma5':B,'UltimateIntermediateGamma5':ultimate,'CanonicalOriginalP8084':new[3],'IntermediateOriginalP':old[3],'CanonicalOriginalP0_8078':cp[-1],'CanonicalCommonP0':common,'IntermediateP0':mparts[-1],'IntermediateWholeU':e['e']['oldU'],'CanonicalC1U9325':e['e']['newU']}
p=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(p.read_bytes()).hexdigest()==RP;body=[]
for st in ast.parse(p.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(p)};exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay']
def check(c):
 assert time.monotonic()-START<25
 assert(c['source_U_pin'],c['field_intake_pin'],c['canonical_X0_pin'],c['parent_certificate_sha256'])==(UP,DP,XP,PP)
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 assert len(c['templates'])==98 and c['templates'][:97]==parent['templates']and c['terms'][:len(parent['terms'])]==parent['terms']
 assert {k:it(c,v)for k,v in c['definitions'].items()}==expected
 root=c['templates'][-1];assert c['roots']==[root['name']]==['canonicalInputPGamma5OuterObjectsTo28_29']
 assert not root['parameters']and not root['guards']and it(c,root['output'])==I(A,B)
 assert all(c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]for a,b in root['disequalities'])
 done,sz,dp,ct=replay(c);assert not ct.get('CODE_ALIAS_R00',0);return done,sz,dp,ct
done,sz,dp,ct=check(C);negative=[]
def put(c,j):
 tt=c['terms'];ix={tuple(t):k for k,t in enumerate(tt)}
 @lru_cache(None)
 def go(v):
  t=ts[v];z=t if t[0]=='NUM'else(t[0],go(t[1]),go(t[2]))
  if z not in ix:ix[z]=len(tt);tt.append(list(z))
  return ix[z]
 return go(j)
def reject(name,edit,native=False):
 assert time.monotonic()-START<25
 bad=copy.deepcopy(C);edit(bad)
 try:replay(bad)if native else check(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('accepted corruption',name))
for k in range(53):reject('delete guard '+str(k),lambda c,k=k:c['templates'][-1]['disequalities'].pop(k),True)
reject('open HYP',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'),True)
def selfmp(c):
 j=next(j for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP');c['templates'][-1]['proof'][j]['args'][0]=j
reject('self MP',selfmp,True)
def wronggen(c):next(r for r in c['templates'][-1]['proof']if r['rule']=='GEN')['args'][0]=put(c,N(26))
reject('wrong GEN',wronggen,True)
reject('unpaid ALPHA rule',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','ALPHA'),True)
for name,target in [('ultimate clause overclaim',ultimate),('uniform labels rather than selected binders',uniform(A)),('first domain probe changed',Q(28,I(Db(28,29),Q(29,second)))),('second domain probe changed',Q(28,I(guard,Q(29,I(Db(29,30),tail))))),('first domain omitted',Q(28,Q(29,second))),('second domain omitted',Q(28,I(guard,Q(29,tail))))]:
 reject(name,lambda c,target=target:c['templates'][-1].__setitem__('output',put(c,I(A,target))))
reject('reverse arrow',lambda c:c['templates'][-1].__setitem__('output',put(c,I(B,A))))
reject('unconditional target',lambda c:c['templates'][-1].__setitem__('output',put(c,B)))
reject('whole P overclaim',lambda c:c['templates'][-1].__setitem__('output',put(c,I(new[3],old[3]))))
reject('unsubstituted source definition',lambda c:c['definitions'].__setitem__('CanonicalCommonGamma5',put(c,it(X,7537))))
reject('wrong source pin',lambda c:c.__setitem__('source_U_pin','0'*64))
reject('wrong parent',lambda c:c['templates'][0].__setitem__('output',put(c,F)))
assert len(negative)==69 and time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_CANONICAL_INPUT_P_GAMMA5_OUTER_PASS','certificate_sha256':LP,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_reader_sha256':SR,'source_P':8084,'source_P0':8078,'source_original_clause':7537,'whole_substitution':[31,26],'ultimate_intermediate_clause_not_claimed':1295,'object_binders_before':[33,34],'object_binders_after':[28,29],'retained_domain_probes':[34,35],'free':[1,26],'templates':len(done),'root_rows':len(C['templates'][-1]['proof']),'guards':53,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Only the two selected object-binder alpha conversions. Exact canonical inner body retained. Ultimate clause, fullP and U remain open.'}
raw=(json.dumps(report,indent=2)+'\n').encode();(H/'canonical-input-p-gamma5-outer-independent-check.json').write_bytes(raw);print(raw.decode())
