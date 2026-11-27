"""Bounded concrete native proof of one membership-atom alpha change.
The output extends the independently reviewed finite distribution templates.
No hypothesis nodes survive export; native GEN is applied only to closed nodes.
"""
from pathlib import Path
from functools import lru_cache
import json,hashlib
from datetime import datetime,timezone
H=Path(__file__).resolve().parent
base=json.loads((H/'native-distribution-template-certificate.json').read_text())
terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']}
def T(k,*a):
 z=(k,*a)
 if z not in ix:
  assert len(terms)<25000
  ix[z]=len(terms);terms.append(list(z))
 return ix[z]
def I(a,b):return T('I',a,b)
def Q(x,a):return T('Q',x,a)
def R(a,b):return T('R',a,b)
def E(a,b):return T('E',a,b)
F=T('NUM',1);ZERO=T('NUM',0)
def N(a):return I(a,F)
def EX(x,a):return N(Q(x,N(a)))
def AND(a,b):return N(I(a,N(b)))
def cadj(a,b):
 z=E(a,b);u=R(a,b);p=R(z,u);q=I(R(a,u),E(u,b))
 return EX(z,Q(u,AND(I(q,p),I(p,q))))
def gate_formula(a,b,c):
 ev=I(E(a,b),Q(c,E(a,b)));mv=I(R(a,b),Q(c,R(a,b)))
 return N(I(ev,I(mv,N(cadj(a,b)))))
@lru_cache(None)
def inst(t,pairs):
 mapping=dict(pairs)
 if t in mapping:return mapping[t]
 z=terms[t]
 if z[0] in ('I','Q','R','E'):return T(z[0],inst(z[1],pairs),inst(z[2],pairs))
 return t
nodes=[];ni={};hypid=0

def node(k,args,form,hyps=()):
 key=(k,tuple(args),form)
 if key not in ni:
  assert len(nodes)<25000
  ni[key]=len(nodes);nodes.append((k,tuple(args),form,frozenset(hyps)))
 return ni[key]
def call(name,*args):
 s=schemas[name];assert len(args)==len(s['parameters']) and not s['guards']
 return node('CALL',(name,tuple(args),()),inst(s['output'],tuple(zip(s['parameters'],args))))
def mp(p,q):
 k,args,form,h=nodes[p];z=terms[form]
 assert z[0]=='I' and z[1]==nodes[q][2],('MP type',p,q,z,nodes[q][2])
 return node('MP',(p,q),z[2],h|nodes[q][3])
def hyp(form):
 global hypid
 hypid+=1
 return node('HYP',(hypid,),form,(hypid,))
def gen(x,p):
 assert not nodes[p][3],('GEN has hypotheses',p)
 return node('GEN',(x,p),Q(x,nodes[p][2]))
def ax(k,*a):
 if k=='H1':x,A=a;form=I(EX(x,Q(x,A)),A)
 elif k=='H2':x,y,A=a;form=I(Q(x,Q(y,A)),Q(y,Q(x,A)))
 elif k=='H4':x,y,z=a;form=I(E(x,y),I(R(z,x),R(z,y)))
 elif k=='H5':x,y=a;form=EX(x,E(y,x))
 elif k=='H6':x,A,B=a;form=I(Q(x,A),I(Q(x,I(A,B)),Q(x,B)))
 elif k=='SYM':x,y=a;form=I(E(x,y),E(y,x))
 elif k=='GATE':x,y,z=a;form=gate_formula(x,y,z)
 else:raise AssertionError(k)
 return node(k,a,form)
def export(name,params,p,diseq=()):
 rows=[];seen={}
 def visit(n):
  if n in seen:return seen[n]
  k,a,form,hyps=nodes[n];assert not hyps and k!='HYP'
  if k=='MP':args=[visit(a[0]),visit(a[1])]
  elif k=='GEN':args=[a[0],visit(a[1])]
  else:args=list(a)
  seen[n]=len(rows);rows.append({'rule':k,'args':args,'formula':form});return seen[n]
 end=visit(p)
 s={'name':name,'parameters':list(params),'guards':[],'disequalities':list(diseq),'output':nodes[p][2],'proof':rows,'endpoint':end}
 schemas[name]=s;return s

# Add the exact already-proved S derivation, using earlier templates only.
sa,sb,sc=[T('VAR','nativeS',c) for c in ('a','b','c')]
sproof=mp(call('exchange',I(sa,sb),I(sa,I(sb,sc)),I(sa,sc)),call('step55',sa,sb,sc))
added=[export('nativeS',(sa,sb,sc),sproof)]
@lru_cache(None)
def identity(A):return mp(call('step11',A,A,A),call('peirce',A,A))
@lru_cache(None)
def abstract(h,p):
 hid=nodes[h][1][0];A=nodes[h][2];k,a,B,hyps=nodes[p]
 if p==h:return identity(A)
 if hid not in hyps:return mp(call('k',B,A),p)
 assert k=='MP',('open non-MP',k)
 major,minor=a;mid=nodes[minor][2]
 return mp(mp(call('nativeS',A,mid,B),abstract(h,major)),abstract(h,minor))
def compose(p,q):
 a,b=terms[nodes[p][2]][1:];bb,c=terms[nodes[q][2]][1:];assert b==bb
 return mp(mp(call('composition',a,b,c),p),q)
def explode(p,A):
 assert nodes[p][2]==F
 witness=mp(call('k',F,Q(ZERO,N(Q(ZERO,A)))),p)
 return mp(ax('H1',ZERO,A),witness)
def dne(p):
 z=terms[nodes[p][2]];assert z[0]=='I' and z[2]==F
 na=z[1];zz=terms[na];assert zz[0]=='I' and zz[2]==F
 A=zz[1];h=hyp(na)
 return mp(call('peirce',A,F),abstract(h,explode(mp(p,h),A)))
@lru_cache(None)
def dne_theorem(A):
 h=hyp(N(N(A)));return abstract(h,dne(h))
def contra(p):
 A,B=terms[nodes[p][2]][1:];nb=hyp(N(B));a=hyp(A)
 return abstract(nb,abstract(a,mp(nb,mp(p,a))))
@lru_cache(None)
def contra_theorem(A,B):
 h=hyp(I(A,B));return abstract(h,contra(h))
def neg_imp_right(p):
 z=terms[nodes[p][2]];assert z[2]==F
 A,B=terms[z[1]][1:];b=hyp(B)
 return abstract(b,mp(p,mp(call('k',B,A),b)))
def neg_imp_left(p):
 z=terms[nodes[p][2]];assert z[2]==F
 A,B=terms[z[1]][1:];na=hyp(N(A));a=hyp(A)
 arrow=abstract(a,explode(mp(na,a),B))
 return dne(abstract(na,mp(p,arrow)))
@lru_cache(None)
def mem_vac(a,b,x):return neg_imp_left(neg_imp_right(ax('GATE',a,b,x)))
def lift(x,p):
 A,B=terms[nodes[p][2]][1:]
 return mp(call('distribution',A,B,x),gen(x,p))
def forall_mp(x,p,q):
 assert terms[nodes[p][2]][0]=='Q'
 A=terms[nodes[p][2]][2];ip=terms[nodes[q][2]][2]
 AA,B=terms[ip][1:];assert A==AA
 return mp(mp(ax('H6',x,A,B),p),q)
def neg_vac(x,A,hv):
 first=lift(x,contra(hv))
 second=compose(contra(ax('H1',x,A)),dne_theorem(Q(x,N(Q(x,A)))))
 return compose(second,first)
def exists_elim(x,A,B,hv,p,q):
 # hv is closed B -> Q_x B; p may contain ordinary local hypotheses.
 nb=hyp(N(B))
 qnb=mp(neg_vac(x,B,hv),nb)
 qarr=forall_mp(x,p,gen(x,contra_theorem(A,B)))
 qna=forall_mp(x,qnb,qarr)
 return dne(abstract(nb,mp(q,qna)))
def specialize(a,x,y):
 A=R(a,x);B=R(a,y);e=E(y,x)
 hr=compose(ax('SYM',y,x),ax('H4',x,y,a))
 hs=mp(call('exchange',e,A,B),hr)
 h=hyp(Q(x,A));p=forall_mp(x,h,gen(x,hs))
 out=exists_elim(x,e,B,mem_vac(a,y,x),p,ax('H5',x,y))
 return abstract(h,out)
def alpha(a,x,y):
 A=R(a,x)
 spec=specialize(a,x,y)
 paid=compose(lift(x,mem_vac(a,x,y)),ax('H2',x,y,A))
 return compose(paid,lift(y,spec))

a,x,y=[T('VAR','atomAlpha',v) for v in ('a','x','y')]
forward=alpha(a,x,y);reverse=alpha(a,y,x)
assert nodes[forward][2]==I(Q(x,R(a,x)),Q(y,R(a,y)))
assert nodes[reverse][2]==I(Q(y,R(a,y)),Q(x,R(a,x)))
guards=[[a,x],[a,y],[x,y]]
added +=[export('atomAlphaForward',(a,x,y),forward,guards),export('atomAlphaReverse',(a,x,y),reverse,guards)]
cert={'format':'finite-native-alpha-templates-v1','terms':terms,'templates':base['templates']+added,'roots':['atomAlphaForward','atomAlphaReverse'],'source_pin':'fbe5b7a86e142590cc8bbd919bcd32a3988c914e070933fd8b815e09da9a83c4','meaning':'I=4P; Q=4P(body,binder)+2; R=4P+1; E=4P+3; NUM natural literal; GATE exact Q219 CADJ bundle'}
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode()
(H/'native-atom-alpha-certificate.json').write_bytes(raw)
out={'utc':datetime.now(timezone.utc).isoformat(),'status':'GENERATED_TYPED_CLOSED_NATIVE_ALPHA','certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),'term_nodes':len(terms),'internal_builder_nodes':len(nodes),'added_proof_rows':{s['name']:len(s['proof']) for s in added},'source_script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Producer typechecks every MP and rejects open-hypothesis GEN; independent extended checker still required.'}
(H/'native-atom-alpha-generation.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8');print(json.dumps(out))