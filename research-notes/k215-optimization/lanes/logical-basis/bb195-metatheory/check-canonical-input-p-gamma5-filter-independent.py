"""Independent complete two-coordinate Gamma5 filter source and native review."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';START=time.monotonic()
p=H/'check-canonical-input-p-gamma5-well-independent.py';SR='1d0a34e0204001aa5f6689d2cc24afcc39f80fd08622e3b8deada05a52e3cb65';assert hashlib.sha256(p.read_bytes()).hexdigest()==SR
text=p.read_text(encoding='utf-8-sig');assert text.count('\nIPIN=')==1;e={'__file__':str(p)};exec(compile(text.split('\nIPIN=')[0],str(p),'exec'),e)
ts=e['ts'];mk=e['mk'];N=e['N'];I=e['I'];Q=e['Q'];F=e['F'];imp=e['imp'];it=e['it'];local=e['local'];load=e['load'];fv=e['fv'];both=e['both'];AND=e['AND'];normal=e['normal'];sub=e['wit']['sub']
WA,WB=e['A'],e['B'];A,B=e['FILTER_A'],e['FILTER_B'];INNER_A=e['INNER_A'];INNER_B=e['INNER_B'];COMMON=e['COMMON'];ULTIMATE=e['ULTIMATE'];OLDU=e['OLDU'];NEWU=e['NEWU']
assert fv(A)==fv(B)=={1,26,28,29,30}and normal(A)==normal(B)
R=lambda a,b:mk('R',N(a),N(b));IFF=lambda a,b:AND(I(a,b),I(b,a));D=lambda a,k:Q(k,I(R(1,k),R(a,k)))
NB=lambda a,b:AND(Q(4096,IFF(R(a,4096),R(b,4096))),Q(4096,IFF(R(4096,a),R(4096,b))))
def allD(j,z):t=ts[j];assert t[0]=='Q'and ts[t[1]]==('NUM',z);return imp(t[2])
def shape(j,x,y):
 dx,b=allD(j,x);dy,b=allD(b,y);assert dx==D(x,x+1)and dy==D(y,y+1)
 forward,reverse=both(b);out,rhs=imp(forward);rhs2,out2=imp(reverse);assert out==out2 and rhs==rhs2
 app,excluded=both(rhs);assert fv(out)=={1,30,x,y}and fv(app)=={1,26,x,y}and sub(out,30,26)==app
 expected=I(AND(NB(x,28),NB(y,29)),F);assert excluded==expected
 return dx,dy,out,app,excluded
sparts=shape(A,37,38);tparts=shape(B,32,33)
IPIN='0a8a8092e79c9e514aba4be2db2b16a768ccac109b3105553a27976b3cacce31';inner=load(E/'native-canonical-u-input-p-gamma5-inner-domain-prefix-certificate.json',IPIN)
assert INNER_A==it(inner,inner['definitions']['OutputInnerDomainsAlignedGamma5'])and INNER_B==it(inner,inner['definitions']['UltimateInnerTarget'])
LP='bc1a15dfef7872e3eca0e87807df1875917a47d1d1e00988ef31cf876ad2f752';BASE='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
C=load(E/'native-canonical-u-input-p-gamma5-filter-certificate.json',LP);parent=load(K/'native-neighborhood-probe-change-certificate.json',BASE)
expected={'RetainedCanonicalFilter':A,'TargetIntermediateFilter':B,'RetainedCanonicalWell':WA,'TargetIntermediateWell':WB,'InputInnerDomainsAlignedGamma5':INNER_A,'UltimateInnerTarget':INNER_B,'CommonCanonicalGamma5':COMMON,'UltimateIntermediateGamma5':ULTIMATE,'IntermediateWholeU':OLDU,'CanonicalC1U9325':NEWU}
UP='ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7';DP='d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
p=H/'check-native-library-q218.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
for st in ast.parse(p.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(p)};exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay']
def check(c):
 assert time.monotonic()-START<25
 assert(c['source_U_pin'],c['field_intake_pin'],c['canonical_X0_pin'],c['inner_domain_pin'],c['parent_certificate_sha256'])==(UP,DP,XP,IPIN,BASE)
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 assert len(c['templates'])==98 and c['templates'][:97]==parent['templates']and c['terms'][:len(parent['terms'])]==parent['terms']
 assert {k:it(c,j)for k,j in c['definitions'].items()}==expected
 r=c['templates'][-1];assert c['roots']==[r['name']]==['canonicalInputPGamma5RetainedFilterToIntermediateFilter']and not r['parameters']and not r['guards']and it(c,r['output'])==I(A,B)
 assert all(c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]for a,b in r['disequalities'])
 d,sz,de,ct=replay(c);assert not ct.get('CODE_ALIAS_R00',0);return d,sz,de,ct
done,sz,de,counts=check(C);negative=[]
def put(c,j):
 tt=c['terms'];ix={tuple(t):k for k,t in enumerate(tt)}
 @lru_cache(None)
 def go(v):
  t=ts[v];z=t if t[0]=='NUM'else(t[0],go(t[1]),go(t[2]))
  if z not in ix:ix[z]=len(tt);tt.append(list(z))
  return ix[z]
 return go(j)
def reject(name,edit,native=False):
 assert time.monotonic()-START<25;bad=copy.deepcopy(C);edit(bad)
 try:replay(bad)if native else check(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('accepted corruption',name))
for n in(0,54,108):reject('missing representative guard '+str(n),lambda c,n=n:c['templates'][-1]['disequalities'].pop(n),True)
reject('open HYP',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'),True)
def selfmp(c):
 j=next(j for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP');c['templates'][-1]['proof'][j]['args'][0]=j
reject('self MP',selfmp,True)
def badgen(c):next(r for r in c['templates'][-1]['proof']if r['rule']=='GEN')['args'][0]=put(c,N(30))
reject('wrong GEN',badgen,True)
reject('raw substitution rule',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','SUBST'),True)
dx,dy,out,app,excluded=tparts
wrap=lambda out1,app1,ex1:Q(32,I(dx,Q(33,I(dy,IFF(out1,AND(app1,ex1))))))
rowonly=lambda a,b:Q(4096,IFF(R(a,4096),R(b,4096)))
wrong=[('reverse filter direction',I(B,A)),('unconditional target',B),('whole inner overclaim',I(INNER_A,INNER_B)),('Well overclaim',I(WA,WB)),('excluded coordinates swapped',I(A,wrap(out,app,I(AND(NB(33,28),NB(32,29)),F)))),('removed column neighborhoods',I(A,wrap(out,app,I(AND(rowonly(32,28),rowonly(33,29)),F)))),('excluded negation removed',I(A,wrap(out,app,AND(NB(32,28),NB(33,29))))),('excluded AND replaced by OR',I(A,wrap(out,app,I(I(I(NB(32,28),F),NB(33,29)),F)))),('input graph replaced by output',I(A,wrap(out,out,excluded)))]
for name,f in wrong:reject(name,lambda c,f=f:c['templates'][-1].__setitem__('output',put(c,f)))
reject('retained Well changed',lambda c:c['definitions'].__setitem__('RetainedCanonicalWell',put(c,WB)))
reject('wrong inner-domain pin',lambda c:c.__setitem__('inner_domain_pin','0'*64))
reject('changed inherited axiom',lambda c:c['templates'][0].__setitem__('output',put(c,F)))
assert len(negative)==19 and time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_CANONICAL_GAMMA5_FILTER_PASS','certificate_sha256':LP,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_reader_sha256':SR,'inner_domain_pin':IPIN,'definition_ids':[C['definitions']['RetainedCanonicalFilter'],C['definitions']['TargetIntermediateFilter']],'source_members':[37,38],'target_members':[32,33],'excluded_objects':[28,29],'source_graph':26,'output_graph':30,'neighborhood_probe':4096,'both_neighborhood_halves':True,'free':[1,26,28,29,30],'templates':len(done),'root_rows':len(C['templates'][-1]['proof']),'guards':len(C['templates'][-1]['disequalities']),'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact complete filter-field implication only. It retains both member domains, App order and negated conjunction of two full neighborhoods. No whole inner/Gamma5/P/U assembly or kernel claim.'}
raw=(json.dumps(report,indent=2)+'\n').encode();(H/'canonical-input-p-gamma5-filter-independent-check.json').write_bytes(raw);print(raw.decode())
