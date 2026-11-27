from pathlib import Path
import ast,copy,hashlib,json,time
from functools import lru_cache
from datetime import datetime,timezone
R=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization'); H=R/'lanes/logical-basis/bb195-metatheory'; start=time.monotonic()
p=H/'native-empty-p-class-certificate.json';raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()=='6c1561456c4bd64ab8d893c77307e42fe9e72256d8d0d0efe3124f3daed3fb2a';c=json.loads(raw)
parent=json.loads((H/'native-empty-p-domain-certificate.json').read_text());ts=c['terms'];lookup={tuple(t):i for i,t in enumerate(ts)}
def term(*a):return lookup[a]
def num(a):return term('NUM',a)
def I(a,b):return term('I',a,b)
def N(a):return I(a,num(1))
def A(a,b):return N(I(a,N(b)))
def Q(x,a):return term('Q',num(x),a)
def Rel(a,b):return term('R',num(a),num(b))
def iff(a,b):return A(I(a,b),I(b,a))
def D(x):return Q(2,I(Rel(1,2),Rel(x,2)))
def allD(x,a):return Q(x,I(D(x),a))
def EX(x,a):return N(Q(x,N(a)))
def exD(x,a):return EX(x,A(D(x),a))
def nb(x,y):return A(Q(100,iff(Rel(x,100),Rel(y,100))),Q(100,iff(Rel(100,x),Rel(100,y))))
def OR(a,b):return I(N(a),b)
def sing(x,z):return allD(10,iff(Rel(z,10),nb(10,x)))
def dbl(x,y,z):return allD(10,iff(Rel(z,10),OR(nb(10,x),nb(10,y))))
def pair(x,y,p):return exD(8,exD(9,A(sing(x,8),A(dbl(x,y,9),dbl(8,9,p)))))
def app(r,x,y):return exD(5,A(Rel(r,5),pair(x,y,5)))
d=c['definitions'];assert pair(6,7,5)==d['Pair_uvp'];assert pair(6,6,5)==d['Pair_diagonal'];assert app(3,6,7)==d['App_ruv'];assert app(3,6,6)==d['App_diagonal']
cl=allD(6,allD(7,I(app(3,6,7),nb(6,7))));ec=allD(6,N(app(3,6,6)));noapp=allD(6,allD(7,N(app(3,6,7))));empty=allD(5,N(Rel(3,5)))
assert cl==d['Class_row3'] and ec==d['EmptyClass_row3'] and empty==d['Empty_r'] and noapp==d['NoApp']
assert ts[:len(parent['terms'])]==parent['terms']
ps={s['name']:s for s in parent['templates']};ss={s['name']:s for s in c['templates']}
for name,s in ss.items():
 if name in ps:assert s==ps[name],name
assert set(ps)-set(ss)=={'emptySupportedPRelationExistsFixed'}
assert d['P_row3']==parent['definitions']['P_row3'] and d['WitnessWell']==parent['definitions']['WitnessWell']
final=exD(3,exD(14,A(d['WitnessWell'],A(d['P_row3'],A(cl,ec)))))
expected=[I(noapp,cl),I(empty,ec),I(empty,A(cl,ec)),final]
for name,e in zip(c['roots'],expected):assert ss[name]['output']==e and not ss[name]['parameters']
@lru_cache(None)
def free(i):
 t=ts[i]
 if t[0]=='NUM':return frozenset()
 if t[0]=='R':return frozenset([ts[t[1]][1],ts[t[2]][1]])
 if t[0]=='Q':return free(t[2])-{ts[t[1]][1]}
 if t[0]=='I':return free(t[1])|free(t[2])
 raise AssertionError(t)
assert free(final)=={1}
for name in c['roots']:
 for a,b in ss[name]['disequalities']:assert ts[a][0]==ts[b][0]=='NUM' and ts[a][1]!=ts[b][1]
reader=H/'check-native-irreflexivity-r00.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env)
proved,sizes,depths,counts=env['check'](c)
negative=[]
for mode in ('drop_witness_binders','replace_final_by_P','drop_empty','wrong_diagonal','drop_guard','open_hyp'):
 bad=copy.deepcopy(c);b={s['name']:s for s in bad['templates']};z=b[c['roots'][-1]]
 if mode=='drop_witness_binders':z['output']=d['EmptyPClass_row_body']
 elif mode=='replace_final_by_P':z['output']=d['P_row3']
 elif mode=='drop_empty':b[c['roots'][1]]['output']=ec
 elif mode=='wrong_diagonal':b[c['roots'][1]]['output']=I(empty,noapp)
 elif mode=='drop_guard':z['disequalities']=z['disequalities'][1:]
 else:z['proof'][-1]['rule']='HYP'
 try:env['check'](bad)
 except (AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
result={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_SOURCE_AND_NATIVE_REPLAY_PASS','certificate_sha256':hashlib.sha256(raw).hexdigest(),'templates':len(c['templates']),'reconstructed':['D','Pair','App','diagonal App','Class','EmptyClass','four exact roots'],'unchanged_parent':'845078a073f85ff0dcaf6224f772a397d081b8fb91cbdcca8911d131ae2c0042','final_free_labels':sorted(free(final)),'negative_controls':negative,'seconds':time.monotonic()-start,'tree_nodes':sizes[c['roots'][-1]],'scope':'Actual supported empty P class; not U, cardinal D, J, Zero or a kernel theorem.'}
out=R/'review/q218-empty-p-class-root-review.json';assert not out.exists();out.write_text(json.dumps(result,indent=2)+'\n',encoding='utf8');print(json.dumps(result))
