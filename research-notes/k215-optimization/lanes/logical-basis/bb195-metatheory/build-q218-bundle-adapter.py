"""Closed pure-implicational bundle permutation; compact dependency slice only."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
from collections import Counter
import ast,hashlib,json
H=Path(__file__).resolve().parent;ROOT=H.parents[2]
p=ROOT/'lanes/k-schema/viable-alternative/native-r-only-local-library.json'
raw=p.read_bytes();parent='89932d741645a2add40089d7e10039f0d08b498d9441a0e5c617f74a777444f0';assert hashlib.sha256(raw).hexdigest()==parent
base=json.loads(raw);terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
p=H/'native-atom-alpha.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
mod=ast.parse(p.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(p),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
e,m,t=[T('VAR','q218bundle',s)for s in ('e','m','t')]
old=N(I(e,I(m,N(t))));new=N(I(t,I(e,N(m))))
# p:Old, h:T->E->M->F.  p(lambda e m t. h(t)(e)(m)).
p=hyp(old);h=hyp(I(t,I(e,I(m,F))));ee=hyp(e);mm=hyp(m);tt=hyp(t)
f=mp(mp(mp(h,tt),ee),mm);g=abstract(ee,abstract(mm,abstract(tt,f)))
forward=abstract(p,abstract(h,mp(p,g)))
# q:New, g:E->M->T->F.  q(lambda t e m. g(e)(m)(t)).
q=hyp(new);g=hyp(I(e,I(m,I(t,F))));tt=hyp(t);ee=hyp(e);mm=hyp(m)
f=mp(mp(mp(g,ee),mm),tt);h=abstract(tt,abstract(ee,abstract(mm,f)))
reverse=abstract(q,abstract(g,mp(q,h)))
assert nodes[forward][2]==I(old,new) and nodes[reverse][2]==I(new,old)
added=[export('q219BundleToQ218',(e,m,t),forward),export('q218BundleToQ219',(e,m,t),reverse)]
alltemplates=base['templates']+added;byname={s['name']:s for s in alltemplates};roots=[s['name']for s in added]
needed=set()
def need(name):
 if name in needed:return
 needed.add(name)
 for r in byname[name]['proof']:
  if r['rule']=='CALL':need(r['args'][0])
for name in roots:need(name)
selected=[s for s in alltemplates if s['name']in needed]
# The dependency slice must use only restricted rho8, MP and earlier CALLs.
assert {r['rule']for s in selected for r in s['proof']}<={'R8','MP','CALL'}
used=set()
def term(i):
 if i in used:return
 used.add(i)
 if terms[i][0]in('I','Q','R','E'):
  term(terms[i][1]);term(terms[i][2])
for s in selected:
 for i in s['parameters']+[s['output']]:term(i)
 for pair in s['guards']+s.get('disequalities',[]):
  for i in pair:term(i)
 for r in s['proof']:
  term(r['formula'])
  if r['rule']=='CALL':
   for i in r['args'][1]:term(i)
  elif r['rule']=='R8':
   for i in r['args'][:4]:term(i)
order=sorted(used);remap={a:b for b,a in enumerate(order)}
newterms=[]
for i in order:
 a=terms[i];newterms.append([a[0],remap[a[1]],remap[a[2]]] if a[0]in('I','Q','R','E')else a)
out=[]
for s in selected:
 ss={k:v for k,v in s.items()if k not in ('parameters','guards','disequalities','output','proof')}
 ss.update(parameters=[remap[i]for i in s['parameters']],guards=[[remap[i]for i in p]for p in s['guards']],disequalities=[[remap[i]for i in p]for p in s.get('disequalities',[])],output=remap[s['output']],proof=[])
 for r in s['proof']:
  a=r['args']
  if r['rule']=='CALL':a=[a[0],[remap[i]for i in a[1]],a[2]]
  elif r['rule']=='R8':a=[*[remap[i]for i in a[:4]],a[4]]
  ss['proof'].append({'rule':r['rule'],'args':a,'formula':remap[r['formula']]})
 out.append(ss)
cert={'format':'closed-native-q218-bundle-permutation-v1','terms':newterms,'templates':out,'roots':roots,'parent_library_sha256':parent,'q219_source_sha256':'fbe5b7a86e142590cc8bbd919bcd32a3988c914e070933fd8b815e09da9a83c4','q218_source_sha256':'70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd','meaning':'I=4*CantorPair; NUM1 is actual native falsum; e,m,t are opaque natural formula codes; only R8/MP/CALL in dependency closure.'}
p=H/'q218-bundle-adapter-certificate.json';assert not p.exists();raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<1048576;p.write_bytes(raw)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'CLOSED_PURE_NATIVE_BUNDLE_ADAPTER_GENERATED','certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'templates':len(out),'terms':len(newterms),'rules':dict(Counter(r['rule']for s in out for r in s['proof'])),'root_rows':{s['name']:len(s['proof'])for s in out if s['name']in roots},'scope':'Producer typed closed proof; independent compact replay pending. No Q218 GATE is assumed in the adapter.'}
p=H/'q218-bundle-adapter-generation.json';assert not p.exists();p.write_text(json.dumps(r,indent=2)+'\n',encoding='utf-8');print(json.dumps(r,indent=2))