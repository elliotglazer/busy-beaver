"""Close the actual P-typed union witness to U and consume empty P existence.
Two bounded source artifacts; never expand a primitive tree or numeral.
"""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
from collections import Counter
import ast,copy,hashlib,json
H=Path('C:\\Users\\glaze\\Documents\\Codex\\2026-11-12\\k215-optimization\\lanes\\equality-seed\\full-q-n-calculus');OUT=Path('C:\\Users\\glaze\\Documents\\Codex\\2026-11-12\\k215-optimization\\review\\q218-u-integration');M=H.parents[2]/'lanes/logical-basis/bb195-metatheory'
UP='0f6f000fb40060638627d75e5e5f35b8c838ce16a6e99d61cfa5428041639828'
PP='845078a073f85ff0dcaf6224f772a397d081b8fb91cbdcca8911d131ae2c0042'
u_path=H/'native-empty-union-p-witness-certificate.json';p_path=M/'native-empty-p-domain-certificate.json'
assert hashlib.sha256(u_path.read_bytes()).hexdigest()==UP and hashlib.sha256(p_path.read_bytes()).hexdigest()==PP
base=json.loads(u_path.read_text());original=copy.deepcopy(base);pcert=json.loads(p_path.read_text())
terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};templates=list(base['templates']);nodes=[];ni={};hypid=0
builder=M/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
exec(compile(ast.Module(body=[n for n in ast.parse(builder.read_text()).body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
# Only the source term-pool cap is enlarged for the explicit two-parent merge.
# The inherited builder still caps its live proof DAG at25000 nodes.
def T(k,*a):
 key=(k,*a)
 if key not in ix:
  assert len(terms)<50000,('merged symbolic term cap',len(terms))
  ix[key]=len(terms);terms.append(list(key))
 return ix[key]
F=T('NUM',1);ZERO=T('NUM',0);num=lambda n:T('NUM',n)
prior=H/'build-native-empty-union-p-witness.py';assert hashlib.sha256(prior.read_bytes()).hexdigest()=='b7ef269c6ac933fa9c209ac7d17df8a08501cd1cbc532725bf07b97d6d24c94b'
reuse={'Dom','labels','vac','apps','required','intro','right','fv'}
exec(compile(ast.Module(body=[n for n in ast.parse(prior.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in reuse],type_ignores=[]),str(prior),'exec'))
def allD(x,A):return Q(x,I(Dom(x),A))
def split_and(i):
 t=terms[i];assert t[0]=='I' and t[2]==F
 a=terms[t[1]];assert a[0]=='I';b=terms[a[2]];assert b[0]=='I' and b[2]==F
 return a[1],b[1]
NA=base['definitions']['NoApp_empty3'];C=base['definitions']['TypedSource'];A42=base['definitions']['WitnessBody'];Goal=EX(num(42),A42)
d40,tail=split_and(C);d41,tail=split_and(tail);well40,p40=split_and(tail)
assert d40==Dom(num(40)) and d41==Dom(num(41)) and p40==base['definitions']['P_source40']
U=allD(num(40),allD(num(41),I(well40,I(p40,Goal))))
# First quantify support41, keeping NoApp3 and D40 outside with paid vacuity.
HH=AND(NA,d40);hh=hyp(HH);hd=hyp(d41);hw=hyp(well40);hp=hyp(p40)
cc=intro(right(hh),intro(hd,intro(hw,hp)))
g=apps(call('emptyUnionHasPTypedWitnessFixed'),neg_imp_left(hh),cc)
local=abstract(hh,abstract(hd,abstract(hw,abstract(hp,g))))
def quantify_keep(label,Hyp,closed):
 assert terms[nodes[closed][2]][1]==Hyp and not nodes[closed][3]
 hx=hyp(Hyp);qx=mp(vac(Hyp,label),hx)
 out=abstract(hx,forall_mp(num(label),qx,gen(num(label),closed)))
 assert not nodes[out][3];return out
q41=quantify_keep(41,HH,local)
hn=hyp(NA);hd=hyp(d40);unguard=abstract(hn,abstract(hd,mp(q41,intro(hn,hd))))
u_proof=quantify_keep(40,NA,unguard)
assert nodes[u_proof][2]==I(NA,U)
u_schema=export('emptyInitialRelationHasUFixed',(),u_proof,diseq=[list(a) for a in sorted(required(u_proof))])
assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in u_schema['disequalities'])
templates.append(u_schema)
reader=H/'review_native_r00_erasure.py';body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
closure=dict(base);closure.update(format='native-empty-u-closure-v1',templates=templates.copy(),roots=[u_schema['name']],parent_certificate_sha256=UP,definitions={**base['definitions'],'U_row3':U})
_,usizes,udepths,_=replay(closure)
assert len(terms)<25000 and len(nodes)<25000
raw=(json.dumps(closure,separators=(',',':'))+'\n').encode();print('CLOSURE_BYTES',len(raw),flush=True);assert len(raw)<2*1048576
out=OUT/'native-empty-u-closure-certificate.json';assert not out.exists();out.write_bytes(raw);UC=hashlib.sha256(raw).hexdigest()
# Import the accepted P witness and its entire exact source dependency order.
@lru_cache(None)
def mt(i):
 t=pcert['terms'][i]
 return T(t[0],mt(t[1]),mt(t[2])) if t[0] in ('I','Q','R','E') else T(*t)
imports=[]
for old in pcert['templates']:
 s=copy.deepcopy(old);s['parameters']=[mt(i) for i in s['parameters']];s['output']=mt(s['output'])
 for key in ('guards','disequalities'):s[key]=[[mt(a),mt(b)] for a,b in s.get(key,[])]
 for rr in s['proof']:
  rr['formula']=mt(rr['formula']);a=rr['args'];k=rr['rule']
  if k=='CALL':rr['args']=[a[0],[mt(i) for i in a[1]],a[2]]
  elif k in ('MP','CODE_ALIAS_R00'):pass
  elif k=='GEN':rr['args']=[mt(a[0]),a[1]]
  elif k=='R8':rr['args']=[*[mt(i) for i in a[:4]],a[4]]
  else:rr['args']=[mt(i) for i in a]
 if s['name'] in schemas:
  assert s==schemas[s['name']],('different shared native template',s['name'])
 else:schemas[s['name']]=s;templates.append(s);imports.append(s['name'])
P3=mt(pcert['definitions']['P_row3']);OldInner=mt(pcert['definitions']['P_support_body']);OldRow=mt(pcert['definitions']['P_row_body'])
d14,tail=split_and(OldInner);well3,tail=split_and(tail);pp,nn=split_and(tail)
assert d14==Dom(num(14)) and pp==P3 and nn==NA
assert OldRow==AND(Dom(num(3)),EX(num(14),OldInner))
NewInner=AND(d14,AND(well3,AND(P3,AND(U,NA))))
NewRow=AND(Dom(num(3)),EX(num(14),NewInner))
hi=hyp(OldInner);tailh=right(hi);witnessp=right(tailh);p3=neg_imp_left(witnessp);na=right(witnessp)
new_i=intro(neg_imp_left(hi),intro(neg_imp_left(tailh),intro(p3,intro(mp(call('emptyInitialRelationHasUFixed'),na),na))))
inner_map=abstract(hi,new_i);assert nodes[inner_map][2]==I(OldInner,NewInner)
def exmap(label,closed):return contra(lift(num(label),contra(closed)))
hi_map=exmap(14,inner_map)
hr=hyp(OldRow);row_map=abstract(hr,intro(neg_imp_left(hr),mp(hi_map,right(hr))))
assert nodes[row_map][2]==I(OldRow,NewRow)
source=call('emptySupportedPRelationExistsFixed');assert nodes[source][2]==EX(num(3),OldRow)
actual=mp(exmap(3,row_map),source);assert nodes[actual][2]==EX(num(3),NewRow)
new=export('emptySupportedPURelationExistsFixed',(),actual,diseq=[list(a) for a in sorted(required(actual))])
assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in new['disequalities'])
templates.append(new)
final=dict(closure);final.update(format='native-empty-p-u-domain-v1',templates=templates,roots=[u_schema['name'],new['name']],parent_certificate_sha256=UC,p_witness_parent_sha256=PP,
 definitions={**closure['definitions'],'P_row3':P3,'PU_support_body':NewInner,'PU_row_body':NewRow},structural_imports=imports)
# Prune only unused theorem bodies, preserving all term IDs and retained rows.
byname={s['name']:s for s in templates};keep=set()
def visit(n):
 if n in keep:return
 keep.add(n)
 for rr in byname[n]['proof']:
  if rr['rule']=='CALL':visit(rr['args'][0])
for n in final['roots']:visit(n)
final['retained_merged_template_indices']=[i for i,s in enumerate(templates) if s['name'] in keep]
final['templates']=[s for s in templates if s['name'] in keep]
done,sizes,depths,counts=replay(final)
assert fv(new['output'])=={1}
negative=[]
for mode in ('drop_P_in_witness','wrong_support_source','drop_U_guard','wrong_parameter_GEN','open_HYP','wrong_row_exmap'):
 bad=copy.deepcopy(final);look={s['name']:s for s in bad['templates']};us=look[u_schema['name']];fs=look[new['name']]
 if mode=='drop_P_in_witness':fs['output']=EX(num(3),OldRow)
 elif mode=='wrong_support_source':
  rr=next(r for r in fs['proof'] if r['rule']=='CALL' and r['args'][0]=='emptySupportedPRelationExistsFixed');rr['args'][0]='emptyInitialRelationHasPFixed'
 elif mode=='drop_U_guard':us['disequalities']=us['disequalities'][1:]
 elif mode=='wrong_parameter_GEN':
  rr=next(r for r in us['proof'] if r['rule']=='GEN' and r['args'][0]==num(40));rr['args'][0]=num(41)
 elif mode=='open_HYP':fs['proof'][0]['rule']='HYP'
 else:
  rr=next(r for r in fs['proof'] if r['rule']=='GEN' and r['args'][0]==num(3));rr['args'][0]=num(14)
 try:replay(bad)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
raw=(json.dumps(final,separators=(',',':'))+'\n').encode();assert len(raw)<2*1048576,('explicit merge file cap',len(raw))
out=OUT/'native-empty-p-u-domain-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'SOURCE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','closure_sha256':UC,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'p_parent_sha256':PP,'union_parent_sha256':UP,'templates':len(final['templates']),'terms':len(terms),'builder_nodes':len(nodes),
 'roots':{n:{'rows':len(done[n]['proof']),'tree_nodes':sizes[n],'tree_depth':depths[n],'guards':len(done[n]['disequalities'])} for n in final['roots']},
 'actual_witness_free_labels':sorted(fv(new['output'])),'negative_controls':negative,
 'scope':'Exact U closure plus actual supported empty P-and-U relation. No cardinal D, J, Zero, EqD or kernel theorem.'}
out=OUT/'native-empty-p-u-domain-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
