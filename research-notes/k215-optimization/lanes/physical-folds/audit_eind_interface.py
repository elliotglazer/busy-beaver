"""Independent read-only replay and endpoint audit of the linked Eind certificate."""
from pathlib import Path
from functools import lru_cache
import json,gzip,hashlib,itertools,collections,time
P=Path(__file__).parent;L=P.parent;H=L/'integration';OUT=P/'eind-interface-audit';OUT.mkdir(exist_ok=True)
Z=('zero',)
P0=lambda s:('parameter',s)
I=lambda a,b:('I',a,b)
Q=lambda a,b:('Q',a,b)
R=lambda a,b:('R',a,b)
E=lambda a,b:('E',a,b)
F=R(Z,Z)
N=lambda x:I(x,F)
EX=lambda i,x:N(Q(i,N(x)))
AND=lambda x,y:N(I(x,N(y)))
BI=lambda x,y:AND(I(x,y),I(y,x))
ADD=lambda x,y:('add',x,y)
SU=lambda x:('succ',x)
AUX=lambda x,y:SU(ADD(x,y))
a,b,c,d,v,w=map(P0,'abcdvw')
def clause(kind,i,x,y):return BI(R(i,x),R(i,y))if kind=='Bin'else BI(R(x,i),R(y,i))
def EV(i,x,y):return AND(Q(i,clause('Bin',i,x,y)),Q(i,clause('Bout',i,x,y)))
def EI(x,y):return EV(AUX(x,y),x,y)
def seed(x,y,m):
 request=Q(y,I(Q(y,I(R(y,m),m)),m))
 subset=Q(m,I(R(m,x),R(m,y)))
 closure=Q(y,I(R(y,m),N(Q(x,I(Q(x,I(subset,request)),m)))))
 return N(I(I(E(x,y),Q(m,E(x,y))),I(I(R(x,y),Q(m,R(x,y))),Q(m,I(closure,N(request))))))
def ax(rule,p):
 if rule=='K':x,y=p;return I(x,I(y,x))
 if rule=='S':x,y,z=p;return I(I(x,I(y,z)),I(I(x,y),I(x,z)))
 if rule=='DNE':x,=p;return I(N(N(x)),x)
 if rule=='rho1':i,x=p;return EX(i,E(i,x))
 if rule=='rho2':i,x,y=p;return I(Q(i,I(x,y)),I(Q(i,x),Q(i,y)))
 if rule=='rho3':x,y,z=p;return I(E(x,y),I(R(z,x),R(z,y)))
 if rule=='rho4':i,j,x=p;return I(Q(i,Q(j,x)),Q(j,Q(i,x)))
 if rule=='rho5':x,y,z=p;return I(E(z,x),I(R(z,y),R(x,y)))
 if rule=='rho6':i,x=p;return I(EX(i,Q(i,x)),x)
 if rule=='SafeSeed':return seed(*p)
 raise AssertionError(('unapproved rule',rule))

def expand(cert):
 ts=[]
 for k,row in enumerate(cert['terms']):
  tag=row[0]
  if tag=='zero':assert row==['zero'];t=Z
  elif tag=='parameter':assert len(row)==2 and isinstance(row[1],str);t=tuple(row)
  else:
   assert tag in ('I','R','Q','E','add','succ')
   assert len(row)==(2 if tag=='succ'else 3)
   assert all(isinstance(i,int)and 0<=i<k for i in row[1:])
   t=(tag,*(ts[i]for i in row[1:]))
  ts.append(t)
 return ts

@lru_cache(None)
def minimum(t):
 """Evaluate monotone native constructors at all parameter values zero, capped at2."""
 tag=t[0]
 if tag in ('zero','parameter'):return 0
 if tag=='succ':return min(2,minimum(t[1])+1)
 x,y=map(minimum,t[1:])
 if tag=='add':return min(2,x+y)
 pair=(x+y)*(x+y+1)//2+y
 return min(2,4*pair+{'I':0,'R':1,'Q':2,'E':3}[tag])
@lru_cache(None)
def lower(outer,inner):
 """0 means >=,1 means >; -1 means no established native arithmetic bound."""
 if outer==inner:return 0
 tag=outer[0]
 if tag in ('zero','parameter'):return -1
 strict=tag=='succ'or tag in ('R','Q','E')or tag=='I'and minimum(outer)>0
 candidates=[lower(ch,inner)for ch in outer[1:]]
 return max([max(int(strict),v)for v in candidates if v>=0],default=-1)
def unequal(x,y,ass):return x!=y and ((x,y)in ass or(y,x)in ass or lower(x,y)==1 or lower(y,x)==1)

def substitution(t,env):
 if t[0]=='parameter':return env[t[1]]
 if t[0]=='zero':return Z
 return(t[0],*(substitution(x,env)for x in t[1:]))
def parameters(t):return {t[1]}if t[0]=='parameter'else set()if t[0]=='zero'else set().union(*(parameters(x)for x in t[1:]))

expected={};assumptions={}
for dep in ('transport','special','common','final'):expected[dep]={};assumptions[dep]={}
def save(dep,name,goal,ass=()):expected[dep][name]=goal;assumptions[dep][name]=set(ass)
for suffix,x,y,ass in [('generic',a,b,[(a,b),(v,a),(v,b)]),('diagonal',a,a,[])]:
 save('transport','E_to_Ev_'+suffix,I(E(x,y),EV(v,x,y)),ass)
 save('transport','exists_Ev_'+suffix,EX(x,EV(v,x,y)),ass)
for kind in ('Bin','Bout'):
 for suffix,z,x,y,ass in [('generic',d,a,b,[(a,b),(v,d),(v,a),(v,b),(d,a),(d,b)]),('d_eq_a',a,a,b,[(a,b),(v,a),(v,b)]),('d_eq_b',b,a,b,[(a,b),(v,a),(v,b)]),('a_eq_b',d,a,a,[])]:
  save('special',kind+'_spec_'+suffix,I(Q(v,clause(kind,v,x,y)),clause(kind,z,x,y)),ass)
 save('special',kind+'_alpha_same_probe',I(Q(v,clause(kind,v,a,b)),Q(v,clause(kind,v,a,b))))
 save('special',kind+'_alpha_generic',I(Q(v,clause(kind,v,a,b)),Q(w,clause(kind,w,a,b))),[(a,b),(v,w),(v,a),(v,b),(w,a),(w,b)])
 save('special',kind+'_alpha_a_eq_b',I(Q(v,clause(kind,v,a,a)),Q(w,clause(kind,w,a,a))),[(v,w),(v,a),(w,a)])
save('common','Ev_reflexivity',EV(v,a,a))
save('common','Ev_symmetry',I(EV(v,a,b),EV(v,b,a)))
save('common','Ev_transitivity',I(EV(v,a,b),I(EV(v,b,c),EV(v,a,c))))
for suffix,x,y,z,ass in [('generic',a,b,d,[(a,b),(d,a),(d,b)]),('d_eq_a',a,b,a,[(a,b)]),('d_eq_b',a,b,b,[(a,b)]),('a_eq_b',a,a,d,[])]:
 for kind in ('r','l'):
  p0,p1=(R(z,x),R(z,y))if kind=='r'else(R(x,z),R(y,z))
  save('final','Eind_el_'+kind+'_'+suffix,I(EI(x,y),I(p0,p1)),ass)
for suffix,x,y,z in [('distinct',a,b,c),('a_eq_b',a,a,c),('a_eq_c',a,b,a),('b_eq_c',a,b,b),('all_equal',a,a,a)]:
 save('final','Eind_euclid_'+suffix,I(EI(z,x),I(EI(z,y),EI(x,y))),itertools.combinations(sorted({x,y,z}),2))
for suffix,x,y,z,ass in [('generic',a,b,c,[(a,b),(c,a),(c,b),(c,AUX(a,b))]),('bound_collision',a,b,AUX(a,b),[(a,b)]),('a_eq_b',a,a,c,[(c,a),(c,AUX(a,a))]),('both_collisions',a,a,AUX(a,a),[])]:
 save('final','Eind_vac_'+suffix,I(EI(x,y),Q(z,EI(x,y))),ass)
for suffix,x,y,ass in [('generic',a,b,[(a,b)]),('diagonal',a,a,[])]:
 save('final','Eq_Eind_'+suffix,I(E(x,y),EI(x,y)),ass)
 save('final','Eind_ex_'+suffix,EX(x,EI(x,y)),ass)
files={'transport':(H/'neighborhood-transport-certificate.json','c24bdd5f855a680ffc3f04f752e9885d028466e5810f890f117d412b87d1068d'),'special':(H/'neighborhood-specialization-certificate.json.gz','6511f0f67eedf97beea9ab78eb65723a2afd36ce2adbeaa00152f94e35c5c685'),'common':(L/'equality-seed/neighborhood-common-probe-certificate.json','10b0e5f5aa78826f12dd9aec471f884b4d80fd04ba7d6f5da7a4e51d966d6569'),'final':(H/'eind-interface-certificate.json','a229a947e66e75e4551827d16efc630ce164b08abb79c4dd1e7a0dbcb7ae47fa')}
start=time.monotonic();reports={};guard_inventory=[]
for dep,(path,pin)in files.items():
 raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin
 cert=json.loads(gzip.decompress(raw)if path.suffix=='.gz'else raw);ts=expand(cert)
 assert set(cert['outputs'])==set(cert['goals'])==set(expected[dep])
 if dep=='final':
  assert set(cert['dependencies'])=={'transport','special','common'}
  for name,rec in cert['dependencies'].items():assert Path(rec['path'])==files[name][0] and rec['sha256']==files[name][1]
 links=[];linkguards=[]
 for inst in cert.get('instances',[]):
  name,out=inst['dependency'],inst['output'];env={k:ts[i]for k,i in inst['substitution'].items()};goal=expected[name][out];guards=assumptions[name][out]
  used=parameters(goal)|set().union(*(parameters(x)|parameters(y)for x,y in guards))
  assert used==set(env),('parameter substitution mismatch',name,out,used,set(env))
  links.append(substitution(goal,env));linkguards.append([(substitution(x,env),substitution(y,env))for x,y in guards])
 done=[];nodeguards=[];resources=collections.Counter()
 for k,(rule,f,ps,args)in enumerate(cert['nodes']):
  assert 0<=f<len(ts) and all(0<=j<k for j in ps)and all(0<=j<len(ts)for j in args)
  form=ts[f];terms=[ts[j]for j in args];g=[];resources[rule.split(':')[0]]+=1
  if rule=='mp':assert len(ps)==2 and not args and done[ps[0]]==I(done[ps[1]],form)
  elif rule=='gen':assert len(ps)==len(args)==1 and form==Q(terms[0],done[ps[0]])
  elif rule.startswith('lemma:'):
   j=int(rule.split(':')[1]);assert not ps and not args and 0<=j<len(links)and form==links[j];g=linkguards[j]
  else:
   assert not ps and form==ax(rule,terms)
   if rule=='SafeSeed':x,y,m=terms;g=[(m,x),(m,y)]
  done.append(form);nodeguards.append(g)
 checks={}
 for name,k in cert['outputs'].items():
  assert done[k]==ts[cert['goals'][name]]==expected[dep][name],('wrong endpoint',dep,name)
  ass=assumptions[dep][name]
  if 'conditions'in cert:assert {(ts[x],ts[y])for x,y in cert['conditions'][name]}==ass
  seen=set();todo=[k];count=0
  while todo:
   j=todo.pop()
   if j in seen:continue
   seen.add(j);todo.extend(cert['nodes'][j][2])
   for x,y in nodeguards[j]:
    assert unequal(x,y,ass),('unproved numeric guard',dep,name,j,x,y,ass)
    count+=1
    if dep=='final':guard_inventory.append((name,x,y))
  checks[name]=count
 reports[dep]={'sha256':pin,'nodes':len(done),'outputs':len(checks),'guard_checks':checks,'rules':dict(resources)}
print(json.dumps({'status':'PASS','seconds':time.monotonic()-start,'reports':reports},indent=2))
(OUT/'independent-replay.json').write_text(json.dumps({'status':'PASS','seconds':time.monotonic()-start,'reports':reports,'scope':'Independent exact endpoint reconstruction, all closed Hilbert steps and imported guard substitutions; arithmetic uses the Code254 native constructor inequalities.'},indent=2)+'\n')

# Numerical branch coverage is an audit of dispatch, not the arithmetic proof.
# The universal guard argument above uses native constructor inequalities.
def label_value(t,env):
 tag=t[0]
 if tag=='zero':return 0
 if tag=='parameter':return env[t[1]]
 if tag=='constant':return t[1]
 if tag=='succ':return label_value(t[1],env)+1
 if tag=='add':return label_value(t[1],env)+label_value(t[2],env)
 raise AssertionError(('non-label condition',t))
def ground(t,env):
 if t[0]in('zero','parameter','constant','succ','add'):return('constant',label_value(t,env))
 return(t[0],*(ground(x,env)for x in t[1:]))
coverage=collections.Counter()
def branch(name,target,env):
 assert all(label_value(x,env)!=label_value(y,env)for x,y in assumptions['final'][name])
 assert ground(expected['final'][name],env)==ground(target,env),(name,env)
 coverage[name]+=1
for av,bv in itertools.product(range(6),repeat=2):
 env={'a':av,'b':bv}
 for dv in range(14):
  env['d']=dv;suffix='a_eq_b'if av==bv else'd_eq_a'if dv==av else'd_eq_b'if dv==bv else'generic'
  branch('Eind_el_r_'+suffix,I(EI(a,b),I(R(d,a),R(d,b))),env)
  branch('Eind_el_l_'+suffix,I(EI(a,b),I(R(a,d),R(b,d))),env)
 for cv in range(14):
  env['c']=cv
  suffix='all_equal'if av==bv==cv else'a_eq_b'if av==bv else'a_eq_c'if av==cv else'b_eq_c'if bv==cv else'distinct'
  branch('Eind_euclid_'+suffix,I(EI(c,a),I(EI(c,b),EI(a,b))),env)
  if cv!=av and cv!=bv:
   coll=cv==av+bv+1;suffix='both_collisions'if av==bv and coll else'a_eq_b'if av==bv else'bound_collision'if coll else'generic'
   branch('Eind_vac_'+suffix,I(EI(a,b),Q(c,EI(a,b))),env)
 suffix='diagonal'if av==bv else'generic'
 branch('Eq_Eind_'+suffix,I(E(a,b),EI(a,b)),env)
 branch('Eind_ex_'+suffix,EX(a,EI(a,b)),env)
assert set(coverage)==set(expected['final'])
# Explicit nonzero bounds needed by every arithmetic witness.
assert lower(AUX(a,b),a)==lower(AUX(a,b),b)==1
probe_mem=SU(ADD(AUX(a,b),d))
assert all(lower(probe_mem,x)==1 for x in(a,b,d,AUX(a,b)))
probe_euclid=SU(ADD(ADD(AUX(c,a),AUX(c,b)),AUX(a,b)))
assert all(lower(probe_euclid,x)==1 for x in(a,b,c,AUX(c,a),AUX(c,b),AUX(a,b)))
probe_vac=SU(ADD(AUX(a,b),AUX(a,b)))
assert all(lower(probe_vac,x)==1 for x in(a,b,AUX(a,b)))
assert minimum(I(Z,Z))==0 and not unequal(I(Z,Z),Z,set())
assert not unequal(ADD(a,Z),a,set())
assert not unequal(a,a,{(a,a)})
(OUT/'case-and-arithmetic-audit.json').write_text(json.dumps({'status':'PASS','branch_checks':sum(coverage.values()),'branch_coverage':dict(coverage),'universal_arithmetic_witness_checks':['aux>x,y','membership probe>aux,x,y,d','Euclid probe>all endpoints and auxiliary probes','vacuity collision probe>c=aux,x,y'],'zero_alias_controls':['I(0,0)=0 does not prove freshness','add(a,0)=a does not prove freshness','identical terms do not prove freshness'],'scope':'Universal arithmetic bounds from native constructors; finite tests only audit branch dispatch and endpoint preservation.'},indent=2)+'\n')
print('CASE_AND_ARITHMETIC_PASS',sum(coverage.values()))
