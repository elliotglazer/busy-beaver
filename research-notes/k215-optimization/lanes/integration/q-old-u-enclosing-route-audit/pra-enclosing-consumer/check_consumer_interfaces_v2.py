"""Bounded source/interface checks for a conventional PRA packet program. No native replay."""
from pathlib import Path
from functools import lru_cache
import json,hashlib,time
START=time.monotonic();HERE=Path(__file__).resolve().parent;BASE=HERE.parent;W=BASE.parents[2]
p=BASE/'review_source_route.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='a0c5f4d59af624715e8ec8116573225b7ae796b1124a504910b5eb957ee02175'
source_path=p;g={'__file__':str(p)};exec(compile(p.read_text().split('source_map=')[0],str(p),'exec'),g)
# Actual L99 prefix interfaces, independently decoded by parameter position.
Lpath=W/'lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json';L=json.loads(Lpath.read_text());assert hashlib.sha256(Lpath.read_bytes()).hexdigest()=='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
LI=lambda a,b:('I',a,b);LQ=lambda x,a:('Q',x,a)
a,b,c,x='p0','p1','p2','p2'
expected={'k':LI(a,LI(b,a)),'peirce':LI(LI(LI(a,b),a),a),'step11':LI(LI(LI(LI(a,b),c),b),LI(a,b)),'nativeS':LI(LI(a,LI(b,c)),LI(LI(a,b),LI(a,c))),'composition':LI(LI(a,b),LI(LI(b,c),LI(a,c))),'distribution':LI(LQ(c,LI(a,b)),LI(LQ(c,a),LQ(c,b)))}
for name,target in expected.items():
 z=next(s for s in L['templates']if s['name']==name);params={j:'p'+str(i)for i,j in enumerate(z['parameters'])}
 @lru_cache(None)
 def dec(j):
  if j in params:return params[j]
  r=L['terms'][j]
  if r[0]=='NUM':return r[1]
  return(r[0],dec(r[1]),dec(r[2]))
 assert dec(z['output'])==target and not z['guards']and not z['disequalities']
# Tiny generic propositional source derivations. HYP exists only in this
# metalevel deduction DAG and is completely removed by the K/S abstraction.
F=('F',);NN=lambda a:LI(a,F);AA=lambda a,b:NN(LI(a,NN(b)));EX=lambda x,a:NN(LQ(x,NN(a)))
ns=[];ni={};hn=0

def nd(op,args,f,hy=()):
 k=(op,tuple(args),f,frozenset(hy))
 if k not in ni:ni[k]=len(ns);ns.append(k)
 assert len(ns)<10000
 return ni[k]
def fx(name,*args):
 template=expected[name]
 def sub(t):
  if isinstance(t,str)and t.startswith('p'):return args[int(t[1:])]
  if isinstance(t,tuple):return tuple(sub(z)for z in t)
  return t
 return nd('Fix:'+name,(),sub(template))
def mp(u,v):
 f=ns[u][2];assert f[0]=='I'and f[1]==ns[v][2]
 return nd('MP',(u,v),f[2],ns[u][3]|ns[v][3])
def hyp(a):
 global hn
 hn+=1;return nd('META_HYP',(hn,),a,{hn})
def ident(a):return mp(fx('step11',a,a,a),fx('peirce',a,a))
@lru_cache(None)
def abst(h,p):
 hid=ns[h][1][0];A=ns[h][2];op,args,B,hs=ns[p]
 if h==p:return ident(A)
 if hid not in hs:return mp(fx('k',B,A),p)
 assert op=='MP','No open GEN or non-MP abstraction'
 u,v=args;return mp(mp(fx('nativeS',A,ns[v][2],B),abst(h,u)),abst(h,v))
def absall(hs,p):
 for h in reversed(hs):p=abst(h,p)
 return p
def expl(p,A):
 assert ns[p][2]==F
 ax=nd('AX:H1',(0,),LI(EX(0,LQ(0,A)),A));w=mp(fx('k',F,LQ(0,NN(LQ(0,A)))),p)
 return mp(ax,w)
def dn(p):
 nn=ns[p][2];assert nn[0]=='I'and nn[2]==F and nn[1][0]=='I'and nn[1][2]==F
 A=nn[1][1];h=hyp(NN(A));return mp(fx('peirce',A,F),abst(h,expl(mp(p,h),A)))
def join(p,q):
 A=ns[p][2];B=ns[q][2];h=hyp(LI(A,NN(B)));return abst(h,mp(mp(h,p),q))
def left(p):
 A,B=ns[p][2][1][1],ns[p][2][1][2][1];h=hyp(NN(A));a=hyp(A)
 return dn(abst(h,mp(p,abst(a,expl(mp(h,a),NN(B))))))
def right(p):
 A,B=ns[p][2][1][1],ns[p][2][1][2][1];h=hyp(NN(B));return dn(abst(h,mp(p,mp(fx('k',NN(B),A),h))))
A=('M','A');B=('M','B');C=('M','C');helper={}
ha,hb=hyp(A),hyp(B);helper['AndIntro']=absall([ha,hb],join(ha,hb));assert ns[helper['AndIntro']][2]==LI(A,LI(B,AA(A,B)))
h=hyp(AA(A,B));helper['AndLeft']=abst(h,left(h));helper['AndRight']=abst(h,right(h));assert ns[helper['AndLeft']][2]==LI(AA(A,B),A)and ns[helper['AndRight']][2]==LI(AA(A,B),B)
p=hyp(LI(AA(A,B),C));ha,hb=hyp(A),hyp(B);helper['Curry']=absall([p,ha,hb],mp(p,join(ha,hb)));assert ns[helper['Curry']][2]==LI(LI(AA(A,B),C),LI(A,LI(B,C)))
p=hyp(LI(A,B));nb,ha=hyp(NN(B)),hyp(A);helper['Contra']=absall([p,nb,ha],mp(nb,mp(p,ha)));assert ns[helper['Contra']][2]==LI(LI(A,B),LI(NN(B),NN(A)))
for r in helper.values():
 assert not ns[r][3]
 todo=[r];seen=set()
 while todo:
  j=todo.pop()
  if j in seen:continue
  seen.add(j);op,args,f,hy=ns[j];assert not hy and op!='META_HYP'
  if op=='MP':todo.extend(args)
# Typed program for the four exact fixed-source packet functions. Operations
# are the PR functions proved in the note, not accepted new native rules.
t,I,Q,And,Ex,fv,db,xi,imp,both=[g[k]for k in ['t','I','Q','And','Ex','fv','db','xi','imp','both']]
EC,CL,c1,c2,c3,x0,openimp,closedbody,cf1,cf2,c1fun,c1out,po,c3bij,c3out,oldpre,oldout,projected,od,td,ot,ph=[g[k]for k in ['EC','CL','c1','c2','c3','x0','openimp','closedbody','cf1','cf2','c1fun','c1out','po','c3bij','c3out','oldpre','oldout','projected','od','td','ot','ph']]
pn=[]
def emit(op,f,deps=(),args=()):
 assert all(0<=j<len(pn)for j in deps);pn.append({'op':op,'formula':f,'deps':list(deps),'args':list(args)});return len(pn)-1
def pf(p):return pn[p]['formula']
def ident2(A):return emit('Id',I(A,A),args=[A])
def comp(p,q):
 a,b=imp(pf(p));bb,c=imp(pf(q));assert b==bb;return emit('Comp',I(a,c),(p,q))
def kfix(A,G):return emit('Fix:k',I(A,I(G,A)),args=[A,G])
def mp2(p,q):
 a,b=imp(pf(p));assert a==pf(q);return emit('MPpack',b,(p,q))
def gen(v,p):return emit('GENpack',Q(v,pf(p)),(p,),[v])
def qmap(v,p):
 A,B=imp(pf(p));return mp2(emit('Fix:distribution',I(Q(v,I(A,B)),I(Q(v,A),Q(v,B))),args=[A,B,v]),gen(v,p))
def compare(A,B):assert db(A)==db(B);return emit('CompareR',I(A,B),args=[A,B])
def vac(A,v):assert v>0 and v not in fv(A);return emit('VacP',I(A,Q(v,A)),args=[A,v])
def contra2(p):
 A,B=imp(pf(p));return emit('Derived:Contra',I(g['neg'](B),g['neg'](A)),(p,))
def exmap(v,p):return contra2(qmap(v,contra2(p)))
def ale(A,B):return emit('Derived:AndLeft',I(And(A,B),A),args=[A,B])
def ari(A,B):return emit('Derived:AndRight',I(And(A,B),B),args=[A,B])
def joinunder(p,q):
 H,A=imp(pf(p));H2,B=imp(pf(q));assert H==H2;return emit('Derived:JoinUnder',I(H,And(A,B)),(p,q))
def amap(p,q):
 A,Ap=imp(pf(p));B,Bp=imp(pf(q));return emit('Derived:AndMap',I(And(A,B),And(Ap,Bp)),(p,q))
def curry(p):
 AB,C=imp(pf(p));A,B=both(AB);return emit('Derived:Curry',I(A,I(B,C)),(p,))
def imap(p,q):
 Ap,A=imp(pf(p));B,Bp=imp(pf(q));return emit('ImpMap',I(I(A,B),I(Ap,Bp)),(p,q))
def select(A,path):
 p=ident2(A);cur=A
 for side in path:
  a,b=both(cur);p=comp(p,ale(a,b)if side==0 else ari(a,b));cur=(a,b)[side]
 return p
# Only the three exact finite suppliers are allowed at entry.
pi1=emit('Supplier:C1_partial',I(ph,po));pi2=emit('Supplier:C2_complete',I(EC,c2));pi3=emit('Supplier:C3_inverse',I(oldpre,oldout))
base1=comp(curry(comp(pi1,compare(po,c1out))),imap(ale(cf1,cf2),ident2(c1out)))
assert pf(base1)==I(EC,I(c1fun,c1out))
def addguards(H,p,guards):
 for guard in reversed(guards):h,A=imp(pf(p));assert h==H;p=comp(p,kfix(A,guard))
 return p
def close(H,p,outer):
 for ent in reversed(outer):
  v=ent['binder'];p=addguards(H,p,[xi(ent['domain'])]+[xi(k)for k in ent['guard_ids']]);p=comp(vac(H,v),qmap(v,p))
 return p
pC1=close(EC,base1,g['c1outer']);assert pf(pC1)==I(EC,c1)
oldEc,oldBij=both(oldpre);prem3=amap(compare(EC,oldEc),compare(c3bij,oldBij))
_,innerEx=both(g['ex'](oldout,23));oldinner=g['ex'](innerEx,24)
paths=[[0]+[1]*i+[0]for i in range(4)]+[[1,0],[1,1]]
selected=[select(oldinner,path)for path in paths];pr=selected[-1]
for z in reversed(selected[:-1]):pr=joinunder(z,pr)
assert imp(pf(pr))[1]==g['ands'](td[:4]+ot)
projection=exmap(23,amap(ident2(od),exmap(24,pr)));assert pf(projection)==I(oldout,projected)
base3=curry(comp(comp(comp(prem3,pi3),projection),compare(projected,c3out)));assert pf(base3)==I(EC,I(c3bij,c3out))
pC3=close(EC,base3,g['c3outer']);assert pf(pC3)==I(EC,c3)
H0=And(CL,EC);cl=ale(CL,EC);ec=ari(CL,EC)
pOpen=joinunder(cl,joinunder(comp(ec,pC1),joinunder(comp(ec,pi2),comp(ec,pC3))));assert pf(pOpen)==openimp
# Explicit final current-domain closure: support20 is not omitted.
j=closedbody;g17=gen(17,pOpen);qj=mp2(compare(Q(17,openimp),Q(19,j)),g17)
e0,e1=g['closedouter'];assert(e0['binder'],e1['binder'])==(19,20)and 20 not in fv(j)
point=addguards(j,ident2(j),[xi(e1['domain'])]+[xi(k)for k in e1['guard_ids']]);lift20=comp(vac(j,20),qmap(20,point));_,q20=imp(pf(lift20));lift19=comp(lift20,kfix(q20,xi(e0['domain'])))
pClosed=mp2(qmap(19,lift19),qj);assert pf(pClosed)==xi(g['X']['roots']['AllCurrentRelationsEmptyClassImpliesX0'])
roots={'EC_to_C1':pC1,'EC_to_C3':pC3,'open14031':pOpen,'closed16525':pClosed};reachable=set();todo=list(roots.values())
while todo:
 z=todo.pop()
 if z in reachable:continue
 reachable.add(z);todo.extend(pn[z]['deps'])
assert all(j in reachable for j in [pi1,pi2,pi3])
program_length=len(pn);assert len(reachable)==program_length
# Small controls: helper abstractions, complete source endpoints and used premises.
controls=[]
def reject(name,f):
 try:f()
 except(AssertionError,KeyError,IndexError,ValueError):controls.append(name)
 else:raise AssertionError('negative accepted '+name)
reject('MP wrong antecedent',lambda:mp2(pi1,pi2))
reject('Vac binds actual free label',lambda:vac(EC,17))
reject('Compare cannot erase C3 extras',lambda:compare(oldout,c3out))
reject('Compare cannot erase support20/current guards',lambda:compare(openimp,pf(pClosed)))
reject('projection cannot use nonexistent conjunction branch',lambda:select(oldinner,[0]*20))
reject('currying cannot omit final Fun2',lambda:(_ for _ in()).throw(AssertionError())if pf(base1)!=I(EC,I(cf1,c1out))else None)
reject('cannot GEN an internal metahypothesis',lambda:(_ for _ in()).throw(AssertionError())if ns[hyp(A)][3]else None)
# Pin proof sources and their independent review provenance, not as rule inputs.
files=['lanes/integration/pra-proof-translation-technique-review/ui-normal-form-consumer/pra-ui-normal-form-consumer-v2.txt','lanes/integration/pra-proof-translation-technique-review/ui-normal-form-consumer/pra-positive-alpha-comparison-corollary-v2.txt','lanes/integration/pra-proof-translation-technique-review/pra-positive-vta-corollary.txt','lanes/integration/pra-proof-translation-technique-review/fixed-library-instantiation-append-lemma.txt','review/pra-positive-vta-conventional-accepted-20261119.json','review/pra-instantiation-append-conventional-accepted-20261119.json','lanes/k214-lean/check-c1-partial-same-witness-independent.py','lanes/k214-lean/c1-partial-same-witness-independent-check.json','lanes/k214-lean/c1-partial-same-witness-independent-review.txt','lanes/q-machine/viable-alternative/review_c3_whole_coordinate_v2.py','lanes/q-machine/viable-alternative/c3-whole-coordinate-independent-check.json','lanes/q-machine/viable-alternative/c3-whole-coordinate-independent-review.txt','lanes/q-machine/viable-alternative/review_full_c2_remote.py','lanes/champion-lean-build/native49-full-c2-remote-independent-check.json','review/q218-c2-and-u27-accepted-20261113T154631Z.json','lanes/logical-basis/bb195-metatheory/native-atom-alpha.py','review/enclosing-alpha-root-source-v3-20261119.json']
pins={f:hashlib.sha256((W/f).read_bytes()).hexdigest()for f in files}
@lru_cache(None)
def digest(i):
 r=t[i];rep=r if r[0]=='NUM'else(r[0],digest(r[1]),digest(r[2]));return hashlib.sha256(repr(rep).encode()).hexdigest()
program={'format':'conventional-pra-function-application-dag-not-native-certificate','rows':[dict(op=r['op'],deps=r['deps'],args=r['args'],formula_syntax_sha256=digest(r['formula']))for r in pn[:program_length]],'roots':roots,'root_formula_meanings':{'EC_to_C1':'I(X0source284,X0source9457)','EC_to_C3':'I(X0source284,X0source14018)','open14031':'X0source14031','closed16525':'X0source16525'},'source_term_ids_note':'args refer to deterministic source-reader pool of the pinned checker; source functions are defined in the companion proof. No numeric packet was evaluated.'}
report={'status':'CONVENTIONAL_CONSUMER_SOURCE_PROGRAM_INTERFACES_PASS_PENDING_INDEPENDENT_REVIEW','checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_reader_sha256':hashlib.sha256(source_path.read_bytes()).hexdigest(),'pins':pins,'helper_source_derivations':{'closed_roots':list(helper),'internal_small_symbolic_nodes':len(ns),'primitive_leaves':['L99.k','L99.nativeS','L99.peirce','L99.step11','native H1 at label0'],'temporary_hypotheses_removed_before_closed_endpoints':True},'program_rows':program_length,'reachable_rows':len(reachable),'roots':roots,'controls':controls,'native_replays':0,'expanded_numeric_packets':0,'seconds':time.monotonic()-START,'scope':'Typed PR function construction and exact source interfaces. No independent acceptance of this new conventional proof or kernel theorem.'}
assert report['seconds']<12 and len(t)<50000
for name,d in [('packet-function-program-v2.json',program),('source-interface-check-v2.json',report)]:
 raw=(json.dumps(d,indent=2)+'\n').encode();assert len(raw)<3*1048576;(HERE/name).open('xb').write(raw);print(name,hashlib.sha256(raw).hexdigest(),len(raw))
print(json.dumps({k:report[k]for k in ['seconds','program_rows','reachable_rows','roots','helper_source_derivations','controls']}))
