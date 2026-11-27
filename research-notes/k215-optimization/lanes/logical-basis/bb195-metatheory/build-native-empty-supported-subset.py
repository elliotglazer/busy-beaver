"""The exact supported-subrelation emptiness prerequisite for P=sub(P0)."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,json,hashlib,copy
H=Path(__file__).resolve().parent
parent=H/'native-empty-supported-row-certificate.json';PIN='abbc0db5586b933b23d1b152f59800dec8d35baa8a1c7ba9749fcd3c16c0af1b'
assert hashlib.sha256(parent.read_bytes()).hexdigest()==PIN
base=json.loads(parent.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=H/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
mod=ast.parse(builder.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
prior=H/'build-native-empty-row-supported-well.py';assert hashlib.sha256(prior.read_bytes()).hexdigest()=='560d6d90a97246fdb61ccc9e9ae36b279e13b78000fd3aac80a73c9f1b6e7925'
mod=ast.parse(prior.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef) and n.name in ('vac','required')],type_ignores=[]),str(prior),'exec'))
num=lambda n:T('NUM',n)
d,w,r,c,u,v,s,sc=[num(n) for n in (1,2,3,4,6,7,11,12)]
def D(x):return Q(w,I(R(d,w),R(x,w)))
def allD(x,A):return Q(x,I(D(x),A))
@lru_cache(None)
def rename(A,pairs):
 m=dict(pairs)
 if A in m:return m[A]
 t=terms[A]
 if t[0] in ('NUM','VAR'):return A
 return T(t[0],rename(t[1],pairs),rename(t[2],pairs))
AR=base['definitions']['App_ruv'];NR=base['definitions']['NoApp']
AS=rename(AR,((r,s),));NS=rename(NR,((r,s),));WS=rename(base['definitions']['Well_rc'],((r,s),(c,sc)))
Sub=allD(u,allD(v,I(AS,AR)))
# Pointwise contradiction: not AR, AS->AR entails not AS.
hnr=hyp(N(AR));hsub=hyp(I(AS,AR));has=hyp(AS)
local=abstract(hnr,abstract(hsub,abstract(has,mp(hnr,mp(hsub,has)))))
assert nodes[local][2]==I(N(AR),I(I(AS,AR),N(AS)))
def guarded_all_binary(q,A,B,C,pf):
 # pf is CLOSED A->B->C. Insert one domain guard and universal binder.
 hA=hyp(I(D(q),A));hB=hyp(I(D(q),B));hd=hyp(D(q))
 out=mp(mp(pf,mp(hA,hd)),mp(hB,hd))
 curried=abstract(hA,abstract(hB,abstract(hd,out)))
 qA=hyp(allD(q,A));qB=hyp(allD(q,B))
 result=forall_mp(q,qB,forall_mp(q,qA,gen(q,curried)))
 return abstract(qA,abstract(qB,result))
atv=guarded_all_binary(v,N(AR),I(AS,AR),N(AS),local)
atu=guarded_all_binary(u,allD(v,N(AR)),allD(v,I(AS,AR)),allD(v,N(AS)),atv)
assert nodes[atu][2]==I(NR,I(Sub,NS))
new=[export('emptyRelationHasOnlyEmptySubrelationsFixed',(),atu,diseq=[list(p) for p in sorted(required(atu))])]
# Fully restrict the quantified candidate's two coordinates and Well predicate.
hnr=hyp(NR);hwell=hyp(WS)
body=abstract(hnr,abstract(hwell,mp(atu,hnr)))
assert nodes[body][2]==I(NR,I(WS,I(Sub,NS)))
hnr=hyp(NR);hdc=hyp(D(sc))
weakc=abstract(hnr,abstract(hdc,mp(body,hnr)))
atc=compose(vac(NR,sc),lift(sc,weakc))
hnr=hyp(NR);hdr=hyp(D(s))
weakr=abstract(hnr,abstract(hdr,mp(atc,hnr)))
full=compose(vac(NR,s),lift(s,weakr))
expected=I(NR,allD(s,allD(sc,I(WS,I(Sub,NS)))))
assert nodes[full][2]==expected
new.append(export('emptyRelationSupportedSubsetClosureFixed',(),full,diseq=[list(p) for p in sorted(required(full))]))
cert=dict(base);cert.update(format='native-empty-supported-subset-closure-v1',templates=base['templates']+new,roots=[s['name'] for s in new],parent_certificate_sha256=PIN,
 definitions={**base['definitions'],'OtherApp':AS,'OtherNoApp':NS,'OtherWell':WS,'OtherSubsetOriginal':Sub},
 labels={**base['labels'],'other_row':11,'other_support':12})
pout=H/'native-empty-supported-subset-certificate.json';assert not pout.exists()
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<1048576;pout.write_bytes(raw)
reader=H/'check-native-irreflexivity-r00.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env)
replay=env['check'];proved,sizes,depths,counts=replay(cert)
negative=[]
for mode in ('drop_subset','wrong_direction','wrong_row_quantifier','drop_freshness'):
 bad=copy.deepcopy(cert)
 if mode=='drop_subset':bad['templates'][-2]['output']=I(NR,NS)
 elif mode=='wrong_direction':bad['templates'][-2]['output']=I(NS,I(Sub,NR))
 elif mode=='wrong_row_quantifier':[row for row in bad['templates'][-1]['proof'] if row['rule']=='GEN'][-1]['args'][0]=sc
 else:bad['templates'][-1]['disequalities']=bad['templates'][-1]['disequalities'][1:]
 try:replay(bad)
 except (AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
for ss in new:assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in ss['disequalities'])
rpt={'utc':datetime.now(timezone.utc).isoformat(),'status':'REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','parent_sha256':PIN,
 'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'roots':{s['name']:{'compact_rows':len(s['proof']),'primitive_tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']],'constant_guard_count':len(s['disequalities'])} for s in new},
 'negative_controls':negative,'scope':'Exact supported-subset emptiness needed for P=sub(P0); no P0 filter witness or P-domain nonemptiness claimed.'}
pout=H/'native-empty-supported-subset-check.json';assert not pout.exists();pout.write_text(json.dumps(rpt,indent=2)+'\n');print(json.dumps(rpt))
