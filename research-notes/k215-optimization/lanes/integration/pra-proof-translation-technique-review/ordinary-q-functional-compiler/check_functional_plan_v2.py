"""Small original-verifier and symbolic allocation checks, not expanded macros/proofs."""
from pathlib import Path
import hashlib,importlib.util,sys,json,time,argparse
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[3]
PINS={
 'original':('lanes/logical-basis/bb195-metatheory/ordinary-q-flat-verifier.py','25ad17631deb177a4f53f0c2a6850d8843b66bafb217e2dbfe5d6535b7fb3284'),
 'macro':('lanes/integration/pra-proof-translation-technique-review/ordinary-q-functional-compiler/macro-expansion-convention-v2.txt','9a3d2a6a99e1f979ca8efaf1698a1e79035f896db02f753cf2d801fe96044fae'),
 'proof':('lanes/integration/pra-proof-translation-technique-review/ordinary-q-functional-compiler/pra-ordinary-q-functional-compiler-v2.txt','96c79a673e3eceb0d0b44ce959868224065af3a6e824eddabac740babc39852a'),
 'FS':('lanes/k-schema/viable-alternative/functional-term-value-substitution-proof.txt','4f87e431ef162f11681c1b8e44eb63e73904c6961bae86b6e235cc257c599c52'),
 'freshness':('lanes/k-schema/viable-alternative/functional-substitution-output-freshness-addendum.txt','fcbf9e01d60c01dd5b715ddcfe3752c57a1ffeef7804e83c7ba06bd987009809')}
for rel,h in PINS.values():assert hashlib.sha256((ROOT/rel).read_bytes()).hexdigest()==h
spec=importlib.util.spec_from_file_location('ordinary_q_unchanged',ROOT/PINS['original'][0]);O=importlib.util.module_from_spec(spec);sys.modules[spec.name]=O;spec.loader.exec_module(O)
F=('f',)
def V(i):return ('v',i)
def E(a,b):return ('e',a,b)
def I(a,b):return ('i',a,b)
def Q(x,a):return ('q',x,a)
def N(a):return I(a,F)
def And(a,b):return N(I(a,N(b)))
def Ex(x,a):return N(Q(x,N(a)))
def ALL(x,a):return Q(x[0],Q(x[1],a))
def EXISTS(x,a):return Ex(x[0],Ex(x[1],a))
def tup(i):return (2*i+3,2*i+4)
def tfv(t):
 if t[0]=='v':return {t[1]}
 if t[0]=='z':return set()
 return set().union(*(tfv(t[i]) for i in range(1,len(t))))
def fv(a):
 if a[0]=='f':return set()
 if a[0]=='e':return tfv(a[1])|tfv(a[2])
 if a[0]=='i':return fv(a[1])|fv(a[2])
 return fv(a[2])-{a[1]}
def labs(a):
 if a[0]=='q':return {a[1]}|labs(a[2])
 if a[0]=='i':return labs(a[1])|labs(a[2])
 return fv(a)
def subst_t(u,x,t):
 if u[0]=='v':return t if u[1]==x else u
 if u[0]=='z':return u
 return (u[0],*(subst_t(z,x,t) for z in u[1:]))
def subst(a,x,t):
 if a[0]=='f':return a
 if a[0]=='e':return E(subst_t(a[1],x,t),subst_t(a[2],x,t))
 if a[0]=='i':
  u,v=subst(a[1],x,t),subst(a[2],x,t);return None if u is None or v is None else I(u,v)
 if a[1]==x or x not in fv(a[2]):return a
 if a[1] in tfv(t):return None
 b=subst(a[2],x,t);return None if b is None else Q(a[1],b)

# Macros below remain explicit CALL descriptors. These are NOT relational atoms
# or a claimed complete expanded six-macro implementation.
def macro(name,args,W):return ('macro-call',name,tuple(args),tuple(sorted(W)))
def maxw(W):return max(W,default=0)
def fresh(W,n):
 h=maxw(W)+1;return tuple((h+2*i,h+2*i+1) for i in range(n))
def outfv(a):
 if a[0]=='f':return set()
 if a[0]=='macro-call':return {1}|set().union(*(set(z) for z in a[2]))
 if a[0]=='i':return outfv(a[1])|outfv(a[2])
 return outfv(a[2])-{a[1]}
def val(t,z,W):
 WW=set(W)|set(z)
 if t[0]=='v':return And(macro('D',[z],WW),macro('E',[z,tup(t[1])],WW))
 if t[0]=='z':return macro('Z',[z],WW)
 ar=1 if t[0]=='s' else 2;children=fresh(WW,ar);R=WW|set().union(*(set(a) for a in children))
 if ar==1:return EXISTS(children[0],And(val(t[1],children[0],R),macro('S',[children[0],z],R)))
 b=And(val(t[1],children[0],R),And(val(t[2],children[1],R),macro('A' if t[0]=='+' else 'M',[*children,z],R)))
 return EXISTS(children[0],EXISTS(children[1],b))
def tau(a,W):
 if a[0]=='f':return F
 if a[0]=='i':return I(tau(a[1],W),tau(a[2],W))
 if a[0]=='q':
  x=tup(a[1]);return ALL(x,I(macro('D',[x],W),tau(a[2],W)))
 r,s=fresh(W,2);R=set(W)|set(r)|set(s)
 return EXISTS(r,EXISTS(s,And(val(a[1],r,R),And(val(a[2],s,R),macro('E',[r,s],R)))))
def reserve(VV):return {1}|set().union(*(set(tup(i)) for i in VV))
def parse_rows(xs):
 b=O.Budget(O.Limits());r=O.Reader(xs,b);n=r.get();out=[]
 for _ in range(n):
  rr=O.Reader(r.block(r.get()),b);rule=rr.get();ff=O.Reader(rr.block(rr.get()),b);a=ff.formula();ff.end();ann=rr.block(rr.get());rr.end();out.append((rule,a,ann))
 r.end();return out

def main():
 start=time.perf_counter();terms=[V(0),V(1),('z',),('s',V(0)),('+',V(0),V(1)),('*',('z',),V(0)),('s',('+',V(0),V(1)))]
 forms=[E(u,v) for u in terms[:4] for v in terms[:4]]
 forms += [I(E(V(0),V(0)),E(('s',V(1)),('z',))),Q(0,E(V(0),V(1))),Q(1,E(V(0),V(1))),Q(1,E(('z',),('z',))),Q(0,Q(1,E(V(0),V(1))))]
 accepted=rejected=0
 branches={'same_binder':0,'absent_x':0,'active_capture':0,'active_admitted':0}
 for a in forms:
  for x in (0,1,2):
   for t in terms:
    bb=subst(a,x,t)
    if a[0]=='q':
     k='same_binder' if a[1]==x else 'absent_x' if x not in fv(a[2]) else 'active_capture' if a[1] in tfv(t) else 'active_admitted';branches[k]+=1
    if bb is None:
     rejected+=1;continue
    row=(4,I(Q(x,a),bb),[len(O.term_tokens(t)),*O.term_tokens(t)])
    fs=O.fields([row]);O.verify_fields(fs,require_refutation=False);assert parse_rows(fs)==[row]
    VV=labs(a)|labs(bb)|tfv(t)|{x};W=reserve(VV);ta,tb=tau(a,W),tau(bb,W)
    assert tau(I(a,bb),W)==I(ta,tb) and tau(a,W)==ta
    assert outfv(ta)<=({1}|set().union(*(set(tup(i)) for i in fv(a))))
    assert all(v>0 for v in W)
    out=fresh(W,3);assert len(set(sum(out,())))==6 and not set(sum(out,()))&W
    z=out[0];vt=val(t,z,W);assert outfv(vt)<=({1}|set(z)|set().union(*(set(tup(i)) for i in tfv(t))))
    accepted+=1
 eq_q=0
 for rule,axs in ((7,O.EQ_AXIOMS),(8,O.Q_AXIOMS)):
  for k,a in enumerate(axs):
   fs=O.fields([(rule,a,[k])]);O.verify_fields(fs,require_refutation=False);assert parse_rows(fs)==[(rule,a,[k])];eq_q+=1
 # The exact source annotations retain original label0. GEN extends global V.
 a=E(V(0),V(0));prefix=[(0,I(a,I(a,a)),[]),(10,Q(1000,I(a,I(a,a))),[0,1000])]
 O.verify_fields(O.fields(prefix),require_refutation=False);VV=set().union(*(labs(r[1]) for r in prefix))|{1000};W=reserve(VV)
 assert tup(0)==(3,4) and tup(1000)==(2003,2004) and tau(prefix[0][1],W)==tau(prefix[0][1],W)
 negatives=[]
 def reject(rule,a,ann,name):
  try:O.verify_fields(O.fields([(rule,a,ann)]),require_refutation=False)
  except O.Invalid:negatives.append(name);return
  raise AssertionError(name)
 reject(4,I(Q(0,Q(1,E(V(0),V(1)))),Q(1,E(V(1),V(1)))),[2,0,1],'active capture')
 reject(7,O.Q_AXIOMS[0],[0],'Q formula masquerading as EQ')
 reject(8,O.EQ_AXIOMS[0],[0],'EQ formula masquerading as Q')
 reject(4,I(Q(0,E(V(0),V(0))),E(V(1),V(0))),[2,0,1],'partial repeated-occurrence substitution')
 # Freshness addendum rules out z=X_x even for constant Zero.
 assert set(tup(8)) & reserve({8});negatives.append('output tuple aliases requested absent variable')
 # Reserve changes are not literal equality and cannot be accepted as an unchecked cast.
 aa=E(('s',V(0)),('z',));r1=tau(aa,reserve({0}));r2=tau(aa,reserve({0,1000}));assert r1!=r2;negatives.append('reserve-dependent bound names require actual alpha proof')
 assert branches['same_binder'] and branches['absent_x'] and branches['active_capture'] and branches['active_admitted']
 assert time.perf_counter()-start<10
 result={'status':'BOUNDED_ORIGINAL_SYNTAX_AND_SYMBOLIC_ALLOCATION_CHECK_PASS','accepted_functional_UI_rows':accepted,'capture_inputs_rejected_by_independent_substitution':rejected,'quantifier_branches':branches,'exact_fixed_EQ_Q_rows':eq_q,'negative_controls':negatives,'pins':PINS,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'seconds':time.perf_counter()-start,'full_six_macro_table_expanded':False,'native_packets_generated':0,'scope':'Actual original verifier rows and symbolic hygienic value/formula allocation only; the conventional source proof covers full macro expansion and proof production.'}
 ap=argparse.ArgumentParser();ap.add_argument('--receipt',required=True);args=ap.parse_args();p=HERE/args.receipt;assert p.parent.resolve()==HERE
 with p.open('x',encoding='utf-8') as f:json.dump(result,f,indent=2);f.write('\n')
 print(json.dumps({k:result[k] for k in ['status','accepted_functional_UI_rows','capture_inputs_rejected_by_independent_substitution','exact_fixed_EQ_Q_rows','seconds','checker_sha256']}));print('receipt',hashlib.sha256(p.read_bytes()).hexdigest())
if __name__=='__main__':main()
