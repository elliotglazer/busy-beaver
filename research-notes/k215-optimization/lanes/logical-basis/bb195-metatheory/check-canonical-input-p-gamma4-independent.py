"""Independent source and native audit of canonical input-P Gamma4."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';START=time.monotonic()
p=H/'check-canonical-u-four-domain-arrows-independent.py';SR='3cb1c9c92b27a792834b453b6e393803b8d469b374efb4be99ef538e4a2ce997';assert hashlib.sha256(p.read_bytes()).hexdigest()==SR
text=p.read_text(encoding='utf-8-sig');assert text.count('\nPINS=')==1;e={'__file__':str(p)};exec(compile(text.split('\nPINS=')[0],str(p),'exec'),e)
ts=e['ts'];mk=e['mk'];N=e['N'];I=e['I'];Q=e['Q'];F=e['F'];imp=e['imp'];both=e['both'];ad=e['ad'];ex=e['ex'];fv=e['fv'];it=e['it'];local=e['local'];load=e['load'];X=e['X'];old=e['old'];new=e['new'];sub=e['e']['sub'];unsafe=e['e']['unsafe']
UP='ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7';DP='d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
D=load(E/'native-canonical-u-four-domain-arrows-certificate.json',DP)
assert old==[it(D,j)for j in D['definitions']['old_fields']]
def parts(j,r,s):
 dr,j=ad(j,r);ds,j=ad(j,s);well,j=imp(j);subset,p0=imp(j);return dr,ds,well,subset,p0
def clauses(j):
 out=[]
 for _ in range(10):a,j=both(j);out.append(a)
 return out+[j]
cp=parts(new[3],31,32);mparts=parts(old[3],26,27)
assert new[3]==it(X,8084)and cp[-1]==it(X,8078)and mparts[-1]==it(D,1836)
common=sub(cp[-1],31,26);assert sub(common,32,27)==common
A=clauses(common)[4];B=clauses(mparts[-1])[4];assert clauses(cp[-1])[4]==it(X,7503)and B==it(D,1246)
assert A==sub(it(X,7503),31,26)and A!=B and fv(A)==fv(B)=={1,26}
AND=lambda a,b:I(I(a,I(b,F)),F)
IFF=lambda a,b:AND(I(a,b),I(b,a))
R=lambda a,b:mk('R',N(a),N(b))
Nb=lambda q,a,b:AND(Q(q,IFF(R(a,q),R(b,q))),Q(q,IFF(R(q,a),R(q,b))))
def qlabel(j):assert ts[j][0]=='Q';t=ts[ts[j][1]];assert t[0]=='NUM';return t[1]
def exists(j):q,z=imp(j);assert z==F;v=qlabel(q);return v,ex(j,v)
def gamma4(j):
 r,b=exists(j);dr,b=both(b);s,b=exists(b);ds,b=both(b);well,b=both(b)
 x=qlabel(b);dx,b=ad(b,x);y=qlabel(b);dy,b=ad(b,y)
 fw,bw=both(b);out,rhs=imp(fw);assert bw==I(rhs,out)
 app,nb=both(rhs);assert nb==Nb(4096,x,y)
 assert dr==Q(r+1,I(R(1,r+1),R(r,r+1))) or fv(dr)=={1,r}
 for v,d in((r,dr),(s,ds),(x,dx),(y,dy)):assert fv(d)=={1,v}
 return {'row':r,'support':s,'member_x':x,'member_y':y,'row_domain':dr,'support_domain':ds,'well':well,'member_x_domain':dx,'member_y_domain':dy,'output_app':out,'bound_app':app,'neighborhood':nb}
shapes={'source':gamma4(A),'target':gamma4(B)}
LP='9f1e038471049611cdb77e489acbd4bc638c63f34c107581a6e821c5fd9ba09b';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
C=load(E/'native-canonical-u-input-p-gamma4-certificate.json',LP);parent=load(K/'native-neighborhood-probe-change-certificate.json',PP)
expected={'CanonicalCommonGamma4':A,'IntermediateGamma4':B,'CanonicalOriginalP8084':new[3],'IntermediateOriginalP':old[3],'CanonicalOriginalP0_8078':cp[-1],'CanonicalCommonP0':common,'IntermediateP0':mparts[-1],'IntermediateWholeU':e['oldU'],'CanonicalC1U9325':e['newU']}
p=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(p.read_bytes()).hexdigest()==RP;body=[]
for st in ast.parse(p.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(p)};exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay']
def check(c):
 assert time.monotonic()-START<25
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 assert(c['source_U_pin'],c['field_intake_pin'],c['canonical_X0_pin'],c['parent_certificate_sha256'])==(UP,DP,XP,PP)
 assert len(c['templates'])==98 and c['templates'][:97]==parent['templates']and c['terms'][:len(parent['terms'])]==parent['terms']
 assert {k:it(c,v)for k,v in c['definitions'].items()}==expected
 root=c['templates'][-1];assert c['roots']==[root['name']]==['canonicalInputPGamma4ToIntermediate']
 assert not root['parameters']and not root['guards']and it(c,root['output'])==I(A,B)
 assert all(c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]for a,b in root['disequalities'])
 done,size,depth,count=replay(c);assert not count.get('CODE_ALIAS_R00',0)
 return done,size,depth,count
done,size,depth,count=check(C);negative=[]
def put(c,j):
 tt=c['terms'];ix={tuple(t):k for k,t in enumerate(tt)}
 @lru_cache(None)
 def go(v):
  t=ts[v];z=t if t[0]=='NUM'else(t[0],go(t[1]),go(t[2]))
  if z not in ix:ix[z]=len(tt);tt.append(list(z))
  return ix[z]
 return go(j)
def reject(name,mutate,native=False):
 bad=copy.deepcopy(C);mutate(bad)
 try:replay(bad)if native else check(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('accepted corruption',name))
for p in(0,31,63,95,126):reject('delete required guard '+str(p),lambda c,p=p:c['templates'][-1]['disequalities'].pop(p),True)
reject('open HYP',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'),True)
def selfmp(c):
 j=next(j for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP');c['templates'][-1]['proof'][j]['args'][0]=j
reject('self MP',selfmp,True)
def wronggen(c):
 r=next(r for r in c['templates'][-1]['proof']if r['rule']=='GEN');r['args'][0]=put(c,N(26))
reject('wrong GEN',wronggen,True)
reject('extra axiom ALPHA',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','ALPHA'),True)
for name,f in [('reverse implication',I(B,A)),('unconditional target',B),('whole input-P overclaim',I(new[3],old[3])),('whole U overclaim',I(e['oldU'],e['newU']))]:reject(name,lambda c,f=f:c['templates'][-1].__setitem__('output',put(c,f)))
reject('original unsubstituted source',lambda c:c['definitions'].__setitem__('CanonicalCommonGamma4',put(c,it(X,7503))))
reject('source input/output P swap',lambda c:c['definitions'].__setitem__('CanonicalOriginalP8084',put(c,new[7])))
reject('wrong source U pin',lambda c:c.__setitem__('source_U_pin','0'*64))
reject('unpaid parent change',lambda c:c['templates'][0].__setitem__('output',put(c,F)))
# Domain loss is tested against the exact source output, not a semantic simplifier.
for key in('row_domain','support_domain','well','member_x_domain','member_y_domain'):
 def replace(j,old,new):
  if j==old:return new
  t=ts[j]
  if t[0]=='NUM':return j
  return mk(t[0],replace(t[1],old,new),replace(t[2],old,new))
 weaker=replace(B,shapes['target'][key],I(F,F));assert weaker!=B
 reject('lost target '+key,lambda c,weaker=weaker:c['templates'][-1].__setitem__('output',put(c,I(A,weaker))))
assert len(negative)==22 and time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_CANONICAL_INPUT_P_GAMMA4_PASS','certificate_sha256':LP,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_reader_sha256':SR,'canonical_source_pin':XP,'intermediate_source_pin':UP,'field_pin':DP,'source_P':8084,'source_P0':8078,'source_original_clause':7503,'substitution':[31,26],'target_P0':1836,'target_clause':1246,'free':[1,26],'typed_clause_roles':{side:{k:v for k,v in d.items()if k in('row','support','member_x','member_y')}for side,d in shapes.items()},'templates':len(done),'root_rows':len(C['templates'][-1]['proof']),'guards':len(C['templates'][-1]['disequalities']),'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact fifth P0 clause only. Full source/context recovered independently; actual finite native replay. No outer-P alpha, fullP, U or kernel claim.'}
raw=(json.dumps(report,indent=2)+'\n').encode();(H/'canonical-input-p-gamma4-independent-check.json').write_bytes(raw);print(raw.decode())
