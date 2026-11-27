"""Exact C3 antecedent source inventory; no native proof construction/replay."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';start=time.monotonic()
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';OP='f5b2bb840d39ae21fc4f3e67848bf4c143dc8c582f17c71d754aadf7493d0e0e'
X=load(K/'x0-full-definition-block-v1.json',XP);O=load(W/'review/q218-u-integration/native-empty-source-typed-u-inverse-certificate.json',OP)
pairs=[(11,17),(12,19),(31,21),(3,23),(14,24)];sigma={a:b for x,y in pairs for a,b in((x,y),(y,x))};assert len(sigma)==10
p=K/'reconstruct_actual_c3_inverse_witness.py';draft_hash=hashlib.sha256(p.read_bytes()).hexdigest();at=ast.parse(p.read_text(encoding='utf-8-sig'));literal=next(n.value for n in at.body if isinstance(n,ast.Assign)and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='pairs');assert ast.literal_eval(literal)==pairs
# Raw source-field parsing, preserving the original source indices.
def source_ops(c):
 tt=c['terms'];f=next(i for i,t in enumerate(tt)if t==['NUM',1])
 def imp(j):assert tt[j][0]=='I';return tt[j][1:]
 def both(j):a,z=imp(j);assert z==f;a,b=imp(a);b,z=imp(b);assert z==f;return a,b
 def ad(j,z):assert tt[j][0]=='Q'and tt[tt[j][1]]==['NUM',z];return imp(tt[j][2])
 return imp,both,ad
xi,xb,xd=source_ops(X);oi,ob,od=source_ops(O)
j=X['roots']['X0Inverse_X17'];domain_guards=[];typing_guards=[]
for z in(19,20,21,22):
 d,j=xd(j,z);domain_guards.append([z,d])
 if z==20:
  for _ in range(4):a,j=xi(j);typing_guards.append(a)
 if z==22:
  for _ in range(3):a,j=xi(j);typing_guards.append(a)
xbj,xoutput=xi(j);assert xbj==13761
root=next(s for s in O['templates']if s['name']=='emptySourceHasTypedUInverseWitnessFixed');oldprem,oldout=oi(root['output']);oec,obj=ob(oldprem)
xec=X['roots']['EmptyClass_X17'];assert xec==284
xf,rest=xb(xbj);xinj,xonto=xb(rest);xrange,xtotal=xb(xf)
of,rest=ob(obj);oinj,oonto=ob(rest);orange,ototal=ob(of)
ts=[];pool={}
def mk(*t):
 if t not in pool:assert len(ts)<50000;pool[t]=len(ts);ts.append(t)
 return pool[t]
N=lambda n:mk('NUM',n);I=lambda a,b:mk('I',a,b);Q=lambda z,a:mk('Q',N(z),a);F=N(1)
def import_(c,j,perm=None):
 @lru_cache(None)
 def go(j):
  t=c['terms'][j]
  if t[0]=='NUM':return N(t[1]if perm is None else perm.get(t[1],t[1]))
  assert t[0]in('I','R','Q');return mk(t[0],go(t[1]),go(t[2]))
 return go(j)
@lru_cache(None)
def fv(j):
 t=ts[j]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':return frozenset(ts[x][1]for x in t[1:])
 if t[0]=='I':return fv(t[1])|fv(t[2])
 assert t[0]=='Q';return fv(t[2])-{ts[t[1]][1]}
@lru_cache(None)
def labs(j):
 t=ts[j]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':return frozenset(ts[x][1]for x in t[1:])
 if t[0]=='I':return labs(t[1])|labs(t[2])
 assert t[0]=='Q';return labs(t[2])|{ts[t[1]][1]}
# Use the inspected pure-syntax substitution/alignment routines only.
p=H/'inspect-c1-u-remaining-assembly.py';IP='8f5ca5860b0024aa99453f704906be68ffce2cf26b3edc2cb10b7c78678cc5f1';assert hashlib.sha256(p.read_bytes()).hexdigest()==IP
fn=[n for n in ast.parse(p.read_text(encoding='utf-8-sig')).body if isinstance(n,ast.FunctionDef)and n.name in('audit_sub','summarize','alpha_front')];assert len(fn)==3;exec(compile(ast.Module(body=fn,type_ignores=[]),str(p),'exec'))
fields=[]
for name,x,o in [('EmptyClass',xec,oec),('Range',xrange,orange),('TotalUnique',xtotal,ototal),('Injective',xinj,oinj),('Onto',xonto,oonto)]:
 a=import_(X,x);b=import_(O,o,sigma);r=alpha_front(a,b);r.update({'field':name,'canonical_id':x,'old_source_id_before_relocation':o,'direction':'canonical_to_relocated_old'});fields.append(r)
def shape(c,j,perm=None):
 tt=c['terms'];im,bo,ad=source_ops(c);p=perm or{};f=next(i for i,t in enumerate(tt)if t==['NUM',1])
 def q(j):assert tt[j][0]=='Q';return p.get(tt[tt[j][1]][1],tt[tt[j][1]][1]),tt[j][2]
 def allD(j):z,b=q(j);d,b=im(b);return z,d,b
 def exD(j):qq,ff=im(j);assert ff==f;z,b=q(qq);b,ff=im(b);assert ff==f;d,b=bo(b);return z,d,b
 return im,bo,allD,exD
shape_rows={}
for side,c,ids,perm in [('canonical',X,[xrange,xtotal,xinj,xonto],None),('relocated_old',O,[orange,ototal,oinj,oonto],sigma)]:
 im,bo,al,ex=shape(c,0,perm);rg,to,inj,on=ids
 u,du,z=al(rg);v,dv,z=al(z);app,classes=im(z);xs,ys=bo(classes)
 a,da,z=al(to);xx,z=im(z);b,db,z=ex(z);ap,uniq=bo(z);k,dk,z=al(uniq);apk,nb=im(z)
 iu,idu,z=al(inj);iv,idv,z=al(z);iap,z=im(z);ik,idk,z=al(z);iapk,inb=im(z)
 ov,odv,z=al(on);oy,z=im(z);ou,odu,oapp=ex(z)
 shape_rows[side]={'Range':{'members':[u,v],'domains':[du,dv],'App':app,'classes':[xs,ys]},'TotalUnique':{'members':[a,b,k],'domains':[da,db,dk],'source_class':xx,'App':ap,'App_second':apk,'Nb':nb},'Injective':{'members':[iu,iv,ik],'domains':[idu,idv,idk],'App':iap,'App_second':iapk,'Nb':inb},'Onto':{'members':[ov,ou],'domains':[odv,odu],'target_class':oy,'App':oapp}}
assert [r['free_labels']for r in fields]==[[1,17],[1,17,19,21],[1,17,21],[1,21],[1,19,21]]
CP='a7b288eb50822379cafbed454020a16934b56a85773138e0fc86e80b31bec32c'; CC=load(K/'native-c2-canonical-empty-supplied-witness-certificate.json',CP); ecgoal=I(import_(X,xec),import_(O,oec,sigma)); matches=[sc['name']for sc in CC['templates'][140:]if not sc['parameters']and import_(CC,sc['output'])==ecgoal]; assert len(matches)==1
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'SOURCE_INTAKE_ONLY_NOT_NATIVE_PROOF','source_pins':{'full_x0':XP,'inverse_witness':OP,'coordinate_draft':draft_hash,'pure_syntax_inspection':IP},'coordinate_swaps':pairs,'canonical_source_bij':xbj,'canonical_output':xoutput,'canonical_D_guards':domain_guards,'canonical_typing_guards':typing_guards,'old_source_premise':oldprem,'old_source_bij':obj,'old_source_output':oldout,'field_arrows':fields,'existing_EC_arrow':{'certificate':CP,'export':matches[0],'literal_endpoint_match':True,'proof_status':'Previously accepted parent; this inspection only checks exact consumption identity'},'exact_shapes':shape_rows,'terms':len(ts),'seconds':time.monotonic()-start,'scope':'Actual source clauses and capture-aware syntax comparison only; no coordinate proof, source theorem or native interface is accepted by this inventory.'}
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-start<25
(H/'c3-antecedent-exact-source-inspection.json').write_bytes(raw)
print(json.dumps({'utc':report['utc'],'EC_reuse':report['existing_EC_arrow'],'seconds':report['seconds'],'terms':report['terms']},indent=2))


