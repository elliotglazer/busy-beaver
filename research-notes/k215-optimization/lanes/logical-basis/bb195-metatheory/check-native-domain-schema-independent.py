"""Independent uniform native domain-probe schema and source consumer audit."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
START=time.monotonic();H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/q-machine/viable-alternative'
CP='c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089';PP='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';LP='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(M/'native-domain-probe-schema-certificate.json',CP);P=load(H/'native-r-only-library-q218.json',PP);S=load(K/'x0-full-definition-block-v1.json',SP);L=load(M/'native-old-u-four-outer-linked-certificate.json',LP)
assert len(C['templates'])==113 and C['templates'][:95]==P['templates']and C['terms'][:len(P['terms'])]==P['terms']and C['source_pin']==P['source_pin']and C['parent_certificate_sha256']==PP
assert not any(t in(['NUM',24],['NUM',25])for t in P['terms'])
ct=[];pool={};bt=[];bp={}
u=H/'check-native-actual-c2-constant-edge-independent.py';assert hashlib.sha256(u.read_bytes()).hexdigest()=='b0628b645f966ba14a218e24766edd2e490e5dcb879f9b115598949196f07711'
names={'mk','canon','imp','conj','allguard','exists','bind','db','fv','bound'}
exec(compile(ast.Module(body=[n for n in ast.parse(u.read_text()).body if isinstance(n,ast.FunctionDef)and n.name in names],type_ignores=[]),str(u),'exec'))
num=lambda n:mk('NUM',n);F=num(1);i=lambda a,b:mk('I',a,b);q=lambda x,a:mk('Q',num(x),a);neg=lambda a:i(a,F);And=lambda a,b:neg(i(a,neg(b)));R=lambda x,y:mk('R',num(x),num(y));D=lambda x,k:q(k,i(R(1,k),R(x,k)))
cm=canon(C['terms']);sm=canon(S['terms']);lm=canon(L['terms']);defs={k:cm[v]for k,v in C['definitions'].items()};xr=C['definitions']['row_parameter'];kr=C['definitions']['fresh_parameter'];x=cm[xr];k=cm[kr]
assert C['terms'][xr]==['VAR','domainProbe','row']and C['terms'][kr]==['VAR','domainProbe','fresh']
Rp=lambda a,b:mk('R',a,b);Qp=lambda a,b:mk('Q',a,b);da=q(2,i(R(1,2),Rp(x,num(2))));dk=Qp(k,i(Rp(num(1),k),Rp(x,k)))
assert defs=={'row_parameter':x,'fresh_parameter':k,'DomainProbe2':da,'DomainFresh':dk}
wantguards={frozenset(z)for z in[(num(1),num(2)),(num(1),k),(num(2),x),(num(2),k),(x,k)]}
GENERIC=['domainProbe2ToFresh','domainFreshToProbe2'];NAMES=GENERIC+['domain'+str(z)+'_'+s for z in range(24,32)for s in('toActual','toFixed')];assert C['roots']==NAMES
for sc,left,right,rows in zip(C['templates'][95:97],[da,dk],[dk,da],[29,33]):
 assert sc['name']in GENERIC and sc['parameters']==[xr,kr]and not sc['guards']and cm[sc['output']]==i(left,right)and len(sc['proof'])==rows
 assert len(sc['disequalities'])==5 and {frozenset((cm[a],cm[b]))for a,b in sc['disequalities']}==wantguards
 assert all(row['rule']in('CALL','MP','GEN','SYM')for row in sc['proof'])
for idx,z in enumerate(range(24,32)):
 for direction in(0,1):
  sc=C['templates'][97+2*idx+direction];left,right=(D(z,2),D(z,z+1))if direction==0 else(D(z,z+1),D(z,2))
  assert not sc['parameters']and not sc['guards']and len(sc['proof'])==1 and cm[sc['output']]==i(left,right)and sc['endpoint']==0
  r=sc['proof'][0];assert r['rule']=='CALL'and r['args'][0]==GENERIC[direction]and [C['terms'][a]for a in r['args'][1]]==[['NUM',z],['NUM',z+1]]and not r['args'][2]
  assert len(sc['disequalities'])==5
  for a,b in sc['disequalities']:assert C['terms'][a][0]==C['terms'][b][0]=='NUM'and C['terms'][a][1]!=C['terms'][b][1]
# Source positions in literal C2 U.
j=sm[S['roots']['X0Constant_X17']]
for z in(19,20,21):_,j=allguard(j,z)
for _ in range(5):_,j=imp(j)
_,j=conj(exists(j,22));_,j=conj(exists(j,23));_,j=conj(j);p,j=conj(j);u,_=conj(j);assert u==sm[13199]
def u_domains(j,last):
 out=[]
 for z in(24,25):d,j=allguard(j,z);out.append(d)
 _,j=imp(j);_,j=imp(j)
 for z in(26,27):d,j=conj(exists(j,z));out.append(d)
 _,j=conj(j);_,j=conj(j)
 for z in last:d,j=allguard(j,z);out.append(d)
 return out
actual=u_domains(u,[28,29]);oldroot=lm[L['definitions']['OuterAlignedOldU']];assert imp(lm[L['output']])[1]==oldroot;old=u_domains(oldroot,[6,7])
expectedIDs=[34,375,380,589,594,723]
assert actual==[sm[j]for j in expectedIDs]
for idx,z in enumerate(range(24,30)):
 assert actual[idx]==D(z,z+1)
 if z<=27:assert old[idx]==D(z,2)
# Locate deeper30/31 specifically at the actual Gamma0 filter, beyond raw identity.
assert p==sm[11490];_,j=allguard(p,24);_,j=allguard(j,25);_,j=imp(j);_,p0=imp(j);gamma0,_=conj(p0);assert gamma0==sm[10767]
for z in(26,27):_,gamma0=allguard(gamma0,z)
_,gamma0=imp(gamma0)
for z in(28,29):_,gamma0=conj(exists(gamma0,z))
_,fil=conj(gamma0);assert fil==sm[10747];d30,j=allguard(fil,30);d31,_=allguard(j,31);assert d30==sm[728]==D(30,31)and d31==sm[1006]==D(31,32)
for z,oi,si in[(24,928,34),(25,932,375),(26,951,380),(27,955,589)]:assert lm[oi]==D(z,2)and sm[si]==D(z,z+1)and C['source_domains'][str(z)]=={'old_outer_link_term':oi,'actual_U_source_term':si}
for z,si in[(28,594),(29,723)]:assert C['source_domains'][str(z)]=={'actual_U_source_term':si}
for z,si in[(30,728),(31,1006)]:assert C['source_domains'][str(z)]=={'actual_full_source_term':si}
rp=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];done,sizes,depths,counts=replay(C);assert len(done)==113 and not counts.get('CODE_ALIAS_R00',0)
negative=[]
def reject(b,label):
 assert time.monotonic()-START<25
 try:replay(b)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for idx in(95,96):
 for g in range(5):
  b=copy.deepcopy(C);del b['templates'][idx]['disequalities'][g];reject(b,str(idx)+'_missing_guard_'+str(g))
 for mode in('undeclared_row','undeclared_fresh','wrongGEN','selfMP','reverse_endpoint','HYP'):
  b=copy.deepcopy(C);sc=b['templates'][idx]
  if mode=='undeclared_row':sc['parameters'].remove(xr)
  elif mode=='undeclared_fresh':sc['parameters'].remove(kr)
  elif mode=='wrongGEN':next(r for r in sc['proof']if r['rule']=='GEN')['args'][0]=xr
  elif mode=='selfMP':
   j,r=next((j,r)for j,r in enumerate(sc['proof'])if r['rule']=='MP');r['args'][0]=j
  elif mode=='reverse_endpoint':sc['output']=C['templates'][191-idx]['output']
  else:sc['proof'][0]['rule']='HYP'
  reject(b,str(idx)+'_'+mode)
valid=[]
for rv,kv in[(0,3),(1,0),(30,31),(100,0),(4096,100),(2,3),(3,1),(3,2),(3,3)]:
 b=copy.deepcopy(C);ts=b['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
 def term(*z):
  if z not in ix:ix[z]=len(ts);ts.append(list(z))
  return ix[z]
 @lru_cache(None)
 def inst(j):
  if j==xr:return term('NUM',rv)
  if j==kr:return term('NUM',kv)
  t=ts[j];return j if t[0]in('NUM','VAR')else term(t[0],inst(t[1]),inst(t[2]))
 for sc in C['templates'][95:97]:
  out=inst(sc['output']);b['templates'].append({'name':sc['name']+'Diagnostic','parameters':[],'guards':[],'disequalities':[[inst(a),inst(c)]for a,c in sc['disequalities']],'output':out,'endpoint':0,'proof':[{'rule':'CALL','args':[sc['name'],[term('NUM',rv),term('NUM',kv)],[]],'formula':out}]})
 if rv==2 or kv in(1,2,rv):reject(b,'invalid_instance_'+str(rv)+'_'+str(kv))
 else:d,_,_,_=replay(b);assert len(d)==115;valid.append([rv,kv])
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_UNIFORM_NATIVE_DOMAIN_SCHEMA_PASS','certificate_sha256':CP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RP,'source_sha256':SP,'old_outer_link_sha256':LP,'templates':len(done),'literal_parent_templates':95,'generic_rows':[29,33],'guards':['1!=2','1!=k','2!=row','2!=k','row!=k'],'concrete_exports':16,'actual_U_domain_terms':expectedIDs,'Gamma0_filter_and_domains':[10747,728,1006],'allowed_extra_instances':valid,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Uniform finite schema for all natural row,k satisfying five stated guards; exact source domain consumers checked. No full Gamma0/U/C1/C2/X0 or arithmetic compiler conclusion.'}
assert report['seconds']<25
out=H/'native-domain-schema-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))

