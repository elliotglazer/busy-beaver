"""Independent bounded pure-R8/MP/CALL replay of the bundle permutation."""
from pathlib import Path
from datetime import datetime,timezone
from collections import Counter
import copy,hashlib,importlib.util,json
H=Path(__file__).resolve().parent;p=H/'q218-bundle-adapter-certificate.json';raw=p.read_bytes();cert=json.loads(raw)
assert hashlib.sha256(raw).hexdigest()=='7d1ffe677a0f02ba42f13e2ec695e936676fcf40b98c2869080904065d36ebb1'

def check(c):
 ts=c['terms'];ix={tuple(t):i for i,t in enumerate(ts)};assert len(ix)==len(ts);fv=[]
 for i,t in enumerate(ts):
  if t[0]=='VAR':assert len(t)==3;fv.append({i})
  elif t[0]=='NUM':assert t==['NUM',1];fv.append(set())
  else:
   assert t[0]=='I'and len(t)==3 and all(type(j)is int and 0<=j<i for j in t[1:]);fv.append(fv[t[1]]|fv[t[2]])
 def I(a,b):return ix[('I',a,b)]
 F=ix[('NUM',1)]
 def subst(i,m):
  if i in m:return m[i]
  t=ts[i];return I(subst(t[1],m),subst(t[2],m))if t[0]=='I'else i
 def down(i,path):
  for ch in path:assert ch in 'LR'and ts[i][0]=='I';i=ts[i][1 if ch=='L'else 2]
  return i
 def order(a,b,w,gs):
  if w[0]=='path':assert len(w)==2 and down(b,w[1])==a
  else:
   assert w[0]=='guard'and len(w)==4 and 0<=w[1]<len(gs)
   p,q=gs[w[1]];assert down(p,w[2])==a and down(b,w[3])==q
 done={};rules=Counter()
 for s in c['templates']:
  name=s['name'];assert name not in done;ps=s['parameters'];scope=set(ps)
  assert len(ps)==len(scope)and all(ts[i][0]=='VAR'for i in ps)
  assert not s.get('disequalities',[])
  for a,b in s['guards']:assert fv[a]|fv[b]<=scope
  vals=[]
  for j,r in enumerate(s['proof']):
   k=r['rule'];a=r['args'];rules[k]+=1;assert k in ('R8','MP','CALL');assert fv[r['formula']]<=scope
   if k=='R8':
    aa,b,cc,u,w=a;assert all(fv[i]<=scope for i in a[:4]);order(u,aa,w,s['guards']);out=I(I(I(cc,u),aa),I(I(aa,cc),I(b,cc)))
   elif k=='MP':
    p,q=a;assert 0<=p<j and 0<=q<j;z=ts[vals[p]];assert z[0]=='I'and z[1]==vals[q];out=z[2]
   else:
    name,args,ws=a;old=done[name];assert len(args)==len(old['parameters'])and len(ws)==len(old['guards'])
    assert all(fv[i]<=scope for i in args);m=dict(zip(old['parameters'],args))
    for (u,v),w in zip(old['guards'],ws):order(subst(u,m),subst(v,m),w,s['guards'])
    out=subst(old['output'],m)
   assert out==r['formula'];vals.append(out)
  assert 0<=s['endpoint']<len(vals)and vals[s['endpoint']]==s['output'];done[s['name']]=s
 assert c['roots']==['q219BundleToQ218','q218BundleToQ219']
 for name in c['roots']:
  s=done[name];assert len(s['parameters'])==3 and not s['guards'];e,m,t=s['parameters']
  old=I(I(e,I(m,I(t,F))),F);new=I(I(t,I(e,I(m,F))),F)
  assert s['output']==(I(old,new)if name=='q219BundleToQ218'else I(new,old))
 return dict(rules)

counts=check(cert);rejected=[]
for mode in ['wrong_falsum','reverse_endpoint','forbidden_HYP','forbidden_GATE','fake_order','forward_CALL','reverse_MP']:
 bad=copy.deepcopy(cert)
 if mode=='wrong_falsum':next(t for t in bad['terms']if t[0]=='NUM')[1]=0
 elif mode=='reverse_endpoint':bad['templates'][-1]['output']=bad['templates'][-2]['output']
 elif mode in ('forbidden_HYP','forbidden_GATE'):bad['templates'][-1]['proof'][0]['rule']=mode[10:]
 elif mode=='fake_order':next(r for s in bad['templates']for r in s['proof']if r['rule']=='R8')['args'][4]=['path','LLLLLL']
 elif mode=='forward_CALL':next(r for r in bad['templates'][-2]['proof']if r['rule']=='CALL')['args'][0]=bad['templates'][-1]['name']
 else:next(r for s in bad['templates']for r in s['proof']if r['rule']=='MP')['args'].reverse()
 try:check(bad)
 except (AssertionError,KeyError,IndexError):rejected.append(mode)
 else:raise AssertionError(('corruption accepted',mode))
sp=importlib.util.spec_from_file_location('size',H/'measure-native-template-size.py');m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m);sizes=m.measure(cert)
roots=[s for s in sizes['templates']if s['name']in cert['roots']]
out={'utc':datetime.now(timezone.utc).isoformat(),'status':'PURE_NATIVE_BUNDLE_PERMUTATION_PASS','certificate_sha256':hashlib.sha256(raw).hexdigest(),'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'rules':counts,'negative_controls':rejected,'roots':[{k:s[k]for k in ('name','compact_rows','endpoint_tree_nodes','expanded_linear_rows','numeric_constructor_depth','parameter_depths')}for s in roots],'scope':'Two unconditional native implications for all opaque numeric E/M/T, actual falsum1. Dependency closure only R8/MP/CALL; no GATE, GEN or completeness.'}
p=H/'q218-bundle-adapter-check.json';assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8');print(json.dumps(out,indent=2))