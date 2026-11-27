"""Small checked adapter absorbing rho3 into the guarded K214 bundle.
No candidate source changes. Uses one pinned, previously checked closed lemma.
"""
from pathlib import Path
import importlib.util,json,hashlib,collections
B=Path(__file__).parent
sp=importlib.util.spec_from_file_location('hilbert',B.parent/'logical-basis/upstream_check_derivation.py')
u=importlib.util.module_from_spec(sp);sp.loader.exec_module(u)
I,Q,R,E,N=u.I,u.Q,u.R,u.E,u.N

def req(b,k,m):return Q(b,I(Q(b,I(R(b,k),m)),m))
def clos(a,b,k,m):
 s=Q(k,I(R(k,a),R(k,b)))
 return Q(b,I(R(b,k),N(Q(a,I(Q(a,I(s,req(b,k,m))),m)))))
def core(a,b,k):return Q(k,I(clos(a,b,k,k),N(req(b,k,k))))
def delta(a,b,k):return I(E(a,b),Q(k,E(a,b)))
def vac(a,b,k):return I(R(a,b),Q(k,R(a,b)))
def cong(a,b,k):return I(E(a,k),I(R(b,a),R(b,k)))
def old(a,b,k):return N(I(delta(a,b,k),I(vac(a,b,k),core(a,b,k))))
def new(a,b,k):return N(I(delta(a,b,k),I(vac(a,b,k),I(cong(a,b,k),core(a,b,k)))))
original=u.ax_formula

def ax(r,v):
 if r=='MergedSeed':return new(*v)
 if r=='DNE':a,=v;return I(N(N(a)),a)
 if r=='ReverseFirst':x,y,z=v;return I(E(x,y),I(R(y,z),R(x,z)))
 if r=='rho5':x,y,z=v;return I(E(x,y),I(R(x,z),R(y,z)))
 assert r in ('K','S','rho6')
 return original(r,v)
u.ax_formula=ax

def projection(a,b,k):
 # MergedSeed -> old SafeSeed, expanded using only K/S and MP.
 ho=u.hyp(I(delta(a,b,k),I(vac(a,b,k),core(a,b,k))))
 hd=u.hyp(delta(a,b,k));hv=u.hyp(vac(a,b,k));hc=u.hyp(cong(a,b,k))
 got=u.mp(u.mp(ho,hd),hv)
 arrow=u.ded(hd,u.ded(hv,u.ded(hc,got)))
 oldseed=u.ded(ho,u.mp(u.ax('MergedSeed',a,b,k),arrow))
 assert u.form(oldseed)==old(a,b,k)
 # The added guarded congruence follows by DNE from the same actual gate.
 nc=u.hyp(N(cong(a,b,k)));hc=u.hyp(cong(a,b,k))
 out=u.mp(u.efq(core(a,b,k)),u.mp(nc,hc))
 c_to_core=u.ded(hc,out)
 lifted=u.mp(u.ax('K',u.form(c_to_core),vac(a,b,k)),c_to_core)
 lifted=u.mp(u.ax('K',u.form(lifted),delta(a,b,k)),lifted)
 cp=u.mp(u.ax('DNE',cong(a,b,k)),u.ded(nc,u.mp(u.ax('MergedSeed',a,b,k),lifted)))
 return oldseed,cp

x,y,z=map(u.P,('x','y','z'))
a,b,k=map(u.P,('a','b','k'))
oldseed,guarded=projection(a,b,k)
# Arbitrary z != y is exactly bundle parameters a=x,b=z,c=y.
generic=projection(x,z,y)[1]
# Missing z=y, assuming x != y. Here a=b=x,c=y obeys the gate.
allowed=projection(x,x,y)[1]
he=u.hyp(E(x,y));h=u.hyp(R(y,x))
xx=u.mp(u.mp(u.ax('ReverseFirst',x,y,x),he),h)
xy=u.mp(u.mp(allowed,he),xx)
yy=u.mp(u.mp(u.ax('rho5',x,y,y),he),xy)
collision=u.ded(he,u.ded(h,yy))
# x=y: the complete family is propositional identity for every z.
diag=u.mp(u.ax('K',I(R(z,x),R(z,x)),E(x,x)),u.ident(R(z,x)))
# Conversely, the old bundle and its old standalone congruence derive the new gate.
hold=u.hyp(old(a,b,k));hc=u.hyp(cong(a,b,k))
harrow=u.hyp(I(delta(a,b,k),I(vac(a,b,k),I(cong(a,b,k),core(a,b,k)))))
hd=u.hyp(delta(a,b,k));hv=u.hyp(vac(a,b,k))
tail=u.mp(u.mp(u.mp(harrow,hd),hv),hc)
oldarrow=u.ded(hd,u.ded(hv,tail))
back=u.ded(hold,u.ded(hc,u.ded(harrow,u.mp(hold,oldarrow))))
outputs={'old_plus_congruence_gives_new':back,'old_bundle_recovered':oldseed,'guarded_congruence':guarded,'rho3_generic':generic,'rho3_z_equals_y':collision,'rho3_x_equals_y':diag}
goals={'old_plus_congruence_gives_new':I(old(a,b,k),I(cong(a,b,k),new(a,b,k))),'old_bundle_recovered':old(a,b,k),'guarded_congruence':cong(a,b,k),
 'rho3_generic':I(E(x,y),I(R(z,x),R(z,y))),
 'rho3_z_equals_y':I(E(x,y),I(R(y,x),R(y,y))),
 'rho3_x_equals_y':I(E(x,x),I(R(z,x),R(z,x)))}
assert u.validate()
# Verify the linked lemma does not import the schema being removed.
raw=(B/'combined-certificate.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='3dc6199b3b476ce91ea8b584027de540a90b85efc606fb56d4bb21a39d8df161'
j=json.loads(raw);ts=[]
for row in j['terms']:ts.append(tuple(row)if row[0]in('zero','parameter')else(row[0],*[ts[v]for v in row[1:]]))
root=j['outputs']['reverse_first_generic'];seen=set();todo=[root]
while todo:
 q=todo.pop()
 if q in seen:continue
 seen.add(q);todo.extend(j['nodes'][q][2])
counts=collections.Counter(j['nodes'][q][0]for q in seen)
assert not counts['rho3']
pa,pb,pd=map(u.P,('a','b','d'))
assert ts[j['nodes'][root][1]]==I(E(pa,pb),I(R(pb,pd),R(pa,pd)))
# Its previously checked guards are a!=b,d!=b. Substitution d=a is valid.
linked={'sha256':hashlib.sha256(raw).hexdigest(),'output':'reverse_first_generic','reachable_nodes':len(seen),'rho3_leaves':counts['rho3'],'substitution':'a=x,b=y,d=x','required_guard':'x!=y'}
# Prune discharged hypotheses; all retained GEN nodes would have to be closed.
keep=set();todo=list(outputs.values())
while todo:
 q=todo.pop()
 if q in keep:continue
 keep.add(q);todo.extend(u.nodes[q]['parents'])
order=sorted(keep);ids={q:i for i,q in enumerate(order)}
ns=[{'rule':u.nodes[q]['rule'],'formula':u.nodes[q]['formula'],'parents':[ids[v]for v in u.nodes[q]['parents']],'args':u.nodes[q]['args']}for q in order]
assert all(not u.nodes[q]['open'] for q in order)
outs={n:ids[q]for n,q in outputs.items()}
# Independent reconstruction uses separate constructor helpers.
def verify(nodes,ends,expected):
 im=lambda p,q:('I',p,q);qu=lambda i,p:('Q',i,p);rl=lambda p,q:('R',p,q);eq=lambda p,q:('E',p,q)
 false=rl(('zero',),('zero',));nt=lambda p:im(p,false)
 def rebuild(rule,v):
  if rule=='K':p,q=v;return im(p,im(q,p))
  if rule=='S':p,q,r=v;return im(im(p,im(q,r)),im(im(p,q),im(p,r)))
  if rule=='DNE':p,=v;return im(nt(nt(p)),p)
  if rule=='rho6':i,p=v;return im(nt(qu(i,nt(qu(i,p)))),p)
  if rule=='rho5':p,q,r=v;return im(eq(p,q),im(rl(p,r),rl(q,r)))
  if rule=='ReverseFirst':p,q,r=v;assert r==p;return im(eq(p,q),im(rl(q,r),rl(p,r)))
  if rule=='MergedSeed':
   a,b,k=v
   req=qu(b,im(qu(b,im(rl(b,k),k)),k))
   sub=qu(k,im(rl(k,a),rl(k,b)))
   cl=qu(b,im(rl(b,k),nt(qu(a,im(qu(a,im(sub,req)),k)))))
   kk=qu(k,im(cl,nt(req)))
   dl=im(eq(a,b),qu(k,eq(a,b)));vv=im(rl(a,b),qu(k,rl(a,b)))
   cc=im(eq(a,k),im(rl(b,a),rl(b,k)))
   return nt(im(dl,im(vv,im(cc,kk))))
  raise AssertionError(rule)
 done=[]
 for i,n in enumerate(nodes):
  r,f,ps,v=n['rule'],n['formula'],n['parents'],n['args']
  assert all(0<=p<i for p in ps)
  if r=='mp':assert len(ps)==2 and done[ps[0]]==im(done[ps[1]],f)
  else:assert not ps and f==rebuild(r,v)
  done.append(f)
 for name,p in ends.items():assert done[p]==expected[name]
 return True
verify(ns,outs,goals)
# All numerical side conditions are disequalities of literal schema parameters.
branch_guards={'old_plus_congruence_gives_new':[],
 'old_bundle_recovered':[(k,a),(k,b)],'guarded_congruence':[(k,a),(k,b)],
 'rho3_generic':[(x,y),(z,y)],'rho3_z_equals_y':[(x,y)],'rho3_x_equals_y':[]}
def check_guards(nodes,ends,guards):
 counts={}
 for name,p in ends.items():
  known={frozenset(pair)for pair in guards[name] if pair[0]!=pair[1]}
  seen=set();todo=[p];count=0
  while todo:
   q=todo.pop()
   if q in seen:continue
   seen.add(q);n=nodes[q];todo.extend(n['parents'])
   if n['rule']=='MergedSeed':
    a,b,k=n['args'];needed=[(k,a),(k,b)]
   elif n['rule']=='ReverseFirst':
    a,b,d=n['args'];needed=[(a,b),(d,b)]
   else:needed=[]
   for pair in needed:
    assert pair[0]!=pair[1] and frozenset(pair)in known,(name,n['rule'],pair)
    count+=1
  counts[name]=count
 return counts
guard_counts=check_guards(ns,outs,branch_guards)
missing=dict(branch_guards);missing['rho3_z_equals_y']=[]
try:check_guards(ns,outs,missing)
except AssertionError:pass
else:raise AssertionError('missing numerical guard accepted')
bad=dict(goals);bad['rho3_z_equals_y']=N(bad['rho3_z_equals_y'])
try:verify(ns,outs,bad)
except AssertionError:pass
else:raise AssertionError('altered endpoint accepted')
terms=[];termids={}
def tid(t):
 if t in termids:return termids[t]
 row=list(t)if t[0]in('zero','parameter')else[t[0],*[tid(x)for x in t[1:]]]
 i=len(terms);terms.append(row);termids[t]=i;return i
small=[[n['rule'],tid(n['formula']),n['parents'],[tid(x)for x in n['args']]]for n in ns]
obj={'format':'shared-formula-hilbert-v1','terms':terms,'nodes':small,'outputs':outs,'goals':{k:tid(v)for k,v in goals.items()},'linked_lemma':linked,'guards':{'old_plus_congruence_gives_new':'none','old_bundle_recovered':'k!=a,b','guarded_congruence':'k!=a,b','rho3_generic':'x!=y,z!=y','rho3_z_equals_y':'x!=y','rho3_x_equals_y':'none'}}
raw=(json.dumps(obj,separators=(',',':'))+'\n').encode();assert len(raw)<300000
stored=json.loads(raw);sts=[]
for row in stored['terms']:sts.append(tuple(row)if row[0]in('zero','parameter')else(row[0],*[sts[v]for v in row[1:]]))
restored=[{'rule':r,'formula':sts[f],'parents':ps,'args':tuple(sts[t]for t in ar)}for r,f,ps,ar in stored['nodes']]
verify(restored,stored['outputs'],{k:sts[v]for k,v in stored['goals'].items()})
(B/'guarded-rho3-merge-certificate.json').write_bytes(raw)
result={'status':'PASS','nodes':len(ns),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'outputs':list(outs),'linked_lemma':linked,'guard_checks':guard_counts,'negative_control':'altered collision endpoint and missing x!=y guard rejected','scope':'Small schematic Hilbert adapter, relative to the pinned reviewed reverse_first_generic theorem and dominated-rho8 K/S/DNE interfaces. No machine/source acceptance change or state saving claimed.'}
(B/'guarded-rho3-merge-result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
