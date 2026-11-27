"""Independent lexical/native review of Gamma5's two existential witnesses."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';START=time.monotonic()
p=H/'check-canonical-input-p-gamma5-domain-prefix-independent.py';SR='7d58c2327f5b4f721f5536ac00b8301940216f211c9f139d3d4e50ef11ab7d46';assert hashlib.sha256(p.read_bytes()).hexdigest()==SR
text=p.read_text(encoding='utf-8-sig');assert text.count('\nPINS=')==1;e={'__file__':str(p)};exec(compile(text.split('\nPINS=')[0],str(p),'exec'),e)
ts=e['ts'];mk=e['mk'];N=e['N'];I=e['I'];Q=e['Q'];F=e['F'];imp=e['imp'];ad=e['ad'];it=e['it'];local=e['local'];load=e['load'];fv=e['fv'];Db=e['D'];g=e['e'];both=g['both'];ex=g['ex'];sub=g['sub'];AND=lambda a,b:I(I(a,I(b,F)),F);EX=lambda z,a:I(Q(z,I(a,F)),F)
PP='08051c118e36fbc17f6e3ee7b29eb5b66e5817fb7aeed7953e1b5bdabe274a57';pfx=load(E/'native-canonical-u-input-p-gamma5-domain-prefix-certificate.json',PP)
whole=e['B'];d28,j=ad(whole,28);d29,A=ad(j,29);ultimate=e['last']
assert whole==it(pfx,pfx['definitions']['OutputDomainAlignedGamma5'])and A==e['inner']==it(pfx,pfx['definitions']['CanonicalInnerBodyRetained'])and ultimate==it(pfx,pfx['definitions']['UltimateInnerBodyUnproved'])
first=sub(ex(A,35),35,30);dr,ex36=both(first);support=sub(ex(ex36,36),36,31);ds,retained=both(support)
B=EX(30,AND(dr,EX(31,support)));assert dr==Db(30,36)and ds==Db(31,37)
assert A!=B and B!=ultimate and fv(A)==fv(B)==fv(ultimate)=={1,26,28,29}
after=Q(28,I(d28,Q(29,I(d29,B))));assert fv(after)=={1,26}
@lru_cache(None)
def uniform(j):
 t=ts[j]
 if t[0]=='NUM':return N({35:30,36:31}.get(t[1],t[1]))
 return mk(t[0],uniform(t[1]),uniform(t[2]))
assert uniform(A)!=B
LP='5fdfdab1b4569e5c8856dd9978a8efc1afa081cf8a727f28cc39306f5c6fb541';BASE='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
C=load(E/'native-canonical-u-input-p-gamma5-witness-alpha-certificate.json',LP);parent=load(K/'native-neighborhood-probe-change-certificate.json',BASE)
up='ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7';dp='d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148';xp='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
expected={'InputInnerWitness':A,'OutputWitnessAligned':B,'UltimateInnerTarget':ultimate,'ParameterPrefixBefore':whole,'ParameterPrefixAfter':after,'IntermediateWholeU':g['e']['e']['oldU'],'CanonicalC1U9325':g['e']['e']['newU']}
p=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(p.read_bytes()).hexdigest()==RP;body=[]
for st in ast.parse(p.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(p)};exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay']
def check(c):
 assert time.monotonic()-START<25
 assert(c['source_U_pin'],c['field_intake_pin'],c['canonical_X0_pin'],c['source_domain_prefix_pin'],c['parent_certificate_sha256'])==(up,dp,xp,PP,BASE)
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 assert len(c['templates'])==98 and c['templates'][:97]==parent['templates']and c['terms'][:len(parent['terms'])]==parent['terms']
 assert {k:it(c,j)for k,j in c['definitions'].items()}==expected
 r=c['templates'][-1];assert c['roots']==[r['name']]==['canonicalInputPGamma5InnerWitnessTo30_31']and not r['parameters']and not r['guards']and it(c,r['output'])==I(A,B)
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
 assert time.monotonic()-START<25
 bad=copy.deepcopy(C);edit(bad)
 try:replay(bad)if native else check(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('accepted corruption',name))
for n in(0,27,53):reject('delete representative guard '+str(n),lambda c,n=n:c['templates'][-1]['disequalities'].pop(n),True)
reject('open HYP',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'),True)
def selfmp(c):
 j=next(j for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP');c['templates'][-1]['proof'][j]['args'][0]=j
reject('self MP',selfmp,True)
def badgen(c):next(r for r in c['templates'][-1]['proof']if r['rule']=='GEN')['args'][0]=put(c,N(26))
reject('wrong GEN',badgen,True)
reject('unproved existential alpha rule',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','EXALPHA'),True)
for name,out in [('reverse polarity',I(B,A)),('unconditional witness',B),('whole prefix overclaim',I(whole,after)),('ultimate inner target',I(A,ultimate)),('uniform labels',I(A,uniform(A))),('row domain probe changed',I(A,EX(30,AND(Db(30,31),EX(31,support))))),('support domain probe changed',I(A,EX(30,AND(dr,EX(31,AND(Db(31,32),retained)))))),('row domain omitted',I(A,EX(30,EX(31,support)))),('support domain omitted',I(A,EX(30,AND(dr,EX(31,retained)))) )]:reject(name,lambda c,out=out:c['templates'][-1].__setitem__('output',put(c,out)))
reject('wrong domain-prefix source',lambda c:c.__setitem__('source_domain_prefix_pin','0'*64))
reject('changed inherited proof',lambda c:c['templates'][0].__setitem__('output',put(c,F)))
assert len(negative)==18 and time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_CANONICAL_GAMMA5_WITNESS_ALPHA_PASS','certificate_sha256':LP,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_reader_sha256':SR,'domain_prefix_pin':PP,'selected_existentials_before':[35,36],'selected_existentials_after':[30,31],'retained_domain_probes':[36,37],'free':[1,26,28,29],'templates':len(done),'root_rows':len(C['templates'][-1]['proof']),'guards':54,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact inner witness alpha only. Domain probes and canonical Well/filter preserved. No prefix lift or ultimate inner/fullGamma5/P/U claim.'}
raw=(json.dumps(report,indent=2)+'\n').encode();(H/'canonical-input-p-gamma5-witness-alpha-independent-check.json').write_bytes(raw);print(raw.decode())
