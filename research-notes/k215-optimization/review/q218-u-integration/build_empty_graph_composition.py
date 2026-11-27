from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,json,hashlib
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization');H=ROOT/'lanes/equality-seed/full-q-n-calculus';M=ROOT/'lanes/logical-basis/bb195-metatheory'
parent=M/'native-r-only-library-q218.json';PIN='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36';assert hashlib.sha256(parent.read_bytes()).hexdigest()==PIN
base=json.loads(parent.read_text());original=copy.deepcopy(base);terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=M/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
exec(compile(ast.Module(body=[s for s in ast.parse(builder.read_text()).body if isinstance(s,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0);num=lambda n:T('NUM',n)
helper=H/'build-native-empty-union-p-witness.py';assert hashlib.sha256(helper.read_bytes()).hexdigest()=='b7ef269c6ac933fa9c209ac7d17df8a08501cd1cbc532725bf07b97d6d24c94b'
want={'iff','Dom','allD','exD','Nb','Sing','Dbl','Pair','App','fv','labels','subst','apps','transport','vac','required','intro','right','lift_allD'}
exec(compile(ast.Module(body=[s for s in ast.parse(helper.read_text()).body if isinstance(s,ast.FunctionDef) and s.name in want],type_ignores=[]),str(helper),'exec'))
u,v,y,f,g,h=map(num,(6,7,33,31,32,3))
AF=I(Dom(v),N(App(f,u,v)));BF=I(Dom(y),N(App(f,u,y)))
assert subst(AF,7,33)==BF
tr=transport(AF,7,33)[0];ed=E(y,v)
swap=mp(call('exchange',ed,AF,BF),tr)
spec=apps(call('nativeSpecializationQuantifiedInputs',v,y,AF,BF),gen(v,swap),gen(v,vac(BF,7)))
assert nodes[spec][2]==I(Q(v,AF),BF)
alpha=compose(vac(Q(v,AF),33),lift(y,spec))
assert nodes[alpha][2]==I(Q(v,AF),Q(y,BF))
new=[]
def save(name,p):
 ss=export(name,(),p,diseq=[list(a) for a in sorted(required(p))]);assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in ss['disequalities']);new.append(ss);return ss
save('emptyCompositionInnerBinderAlignmentFixed',alpha)
Y=AND(Dom(y),AND(App(f,u,y),App(g,y,v)));EXY=EX(y,Y)
hb=hyp(BF);hy=hyp(Y);neg=mp(hb,neg_imp_left(hy));edge=neg_imp_left(right(hy));noY=abstract(hb,abstract(hy,mp(neg,edge)))
qno=lift(y,noY)
assert nodes[qno][2]==I(Q(y,BF),Q(y,N(Y)))
hn=hyp(Q(y,BF));he=hyp(EXY)
noex=abstract(hn,abstract(he,mp(he,mp(qno,hn))))
assert nodes[noex][2]==I(Q(y,BF),N(EXY))
A=App(h,u,v);POINT=iff(A,EXY)
hn=hyp(Q(y,BF));ha=hyp(N(A));a=hyp(A)
fwd=abstract(a,explode(mp(ha,a),EXY));e=hyp(EXY)
rev=abstract(e,explode(mp(mp(noex,hn),e),A));point=abstract(hn,abstract(ha,intro(fwd,rev)))
hn=hyp(Q(y,BF));ha=hyp(I(Dom(v),N(A)));hd=hyp(Dom(v))
local=abstract(hn,abstract(ha,abstract(hd,apps(point,hn,mp(ha,hd)))))
hn=hyp(Q(y,BF));ha=hyp(allD(v,N(A)))
out=forall_mp(v,ha,forall_mp(v,mp(vac(Q(y,BF),7),hn),gen(v,local)))
inner=abstract(hn,abstract(ha,out))
hf=hyp(Q(v,AF));hh=hyp(allD(v,N(A)));both=abstract(hf,abstract(hh,apps(inner,mp(call(new[0]['name']),hf),hh)))
assert nodes[both][2]==I(allD(v,N(App(f,u,v))),I(allD(v,N(A)),allD(v,POINT)))
hf=hyp(I(Dom(u),allD(v,N(App(f,u,v)))));hh=hyp(I(Dom(u),allD(v,N(A))));hd=hyp(Dom(u))
outer=abstract(hf,abstract(hh,abstract(hd,apps(both,mp(hf,hd),mp(hh,hd)))))
NF=allD(u,allD(v,N(App(f,u,v))));NH=allD(u,allD(v,N(A)));COMP=allD(u,allD(v,POINT))
hf=hyp(NF);hh=hyp(NH);out=forall_mp(u,hh,forall_mp(u,hf,gen(u,outer)))
proof=abstract(hf,abstract(hh,out));assert nodes[proof][2]==I(NF,I(NH,COMP));save('emptyGraphsGiveCompositionFixed',proof)
cert=dict(base);cert.update(format='native-empty-graph-composition-v1',templates=base['templates']+new,roots=[s['name'] for s in new],parent_certificate_sha256=PIN,definitions={'NoApp_f31':NF,'NoApp_h3':NH,'Compose_g32_f31_h3':COMP,'OldInnerF':Q(v,AF),'AlignedInnerF':Q(y,BF)},labels={'domain':1,'domain_binder':2,'f':31,'g':32,'h':3,'outer_x':6,'outer_z':7,'middle_y':33,'pair':5,'sing':8,'dbl':9,'member':10,'neighborhood':100})
assert cert['templates'][:-2]==original['templates'] and cert['terms'][:len(original['terms'])]==original['terms']
reader=H/'review_native_r00_erasure.py';prefix=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 prefix.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=prefix,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay'];done,sizes,depths,counts=replay(cert)
negative=[]
for mode in ('drop_f_empty','drop_h_empty','drop_alpha_guard','wrong_alpha_GEN','wrong_comp_GEN','open_HYP','circular_MP','wrong_endpoint'):
 bad=copy.deepcopy(cert);sa=bad['templates'][-2];sc=bad['templates'][-1]
 if mode=='drop_f_empty':sc['output']=terms[sc['output']][2]
 elif mode=='drop_h_empty':bad['terms'].append(['I',NF,COMP]);sc['output']=len(bad['terms'])-1
 elif mode=='drop_alpha_guard':sa['disequalities']=sa['disequalities'][1:]
 elif mode=='wrong_alpha_GEN':next(r for r in sa['proof'] if r['rule']=='GEN' and r['args'][0]==v)['args'][0]=y
 elif mode=='wrong_comp_GEN':next(r for r in sc['proof'] if r['rule']=='GEN' and r['args'][0]==u)['args'][0]=v
 elif mode=='open_HYP':sc['proof'][0]['rule']='HYP'
 elif mode=='circular_MP':
  j=next(j for j,r in enumerate(sc['proof']) if r['rule']=='MP');sc['proof'][j]['args'][0]=j
 else:sc['output']=COMP
 try:replay(bad)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<2**21
assert hashlib.sha256(raw).hexdigest()=='2650e9651c0bcc8dd9c0d7b21da73f990879cd5bdb505ddfd5546e6d086d0ad5'
DEST=Path(__file__).resolve().parent
out=DEST/'native-empty-graph-composition-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'NATIVE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'bytes':len(raw),'templates':len(cert['templates']),'terms':len(terms),'builder_nodes':len(nodes),'negative_controls':negative,'roots':{s['name']:{'rows':len(s['proof']),'tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']],'guards':len(s['disequalities']),'free_labels':sorted(fv(s['output']))} for s in new},'scope':'Exact fixed-label graph composition from two NoApp premises. No hygienic-X0 alpha bridge, typed-U existential integration, arithmetic D/J, or kernel theorem claimed.'}
out=DEST/'native-empty-graph-composition-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))