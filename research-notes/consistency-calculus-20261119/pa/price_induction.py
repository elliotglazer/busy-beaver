"""Price only a concrete binder-free predicate-induction emitter, not a full calculus."""
from pathlib import Path
import sys,json,hashlib
ROOT=Path(__file__).resolve().parent
OLD=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes')
sys.path.insert(0,str(OLD/'formula-encoding'/'pa196-backend'))
import baseline as pa
A=lambda a,b:('A',a,b)
E=lambda a,b:('E',a,b)
def tokens_of(t):return [t] if isinstance(t,str) else tokens_of(t[1])+tokens_of(t[2])+[t[0]]
def balance(xs):
    if len(xs)==1:return xs[0]
    k=len(xs)//2;return balance(xs[:k]),balance(xs[k:])
inc=('CI',1);four=((inc,inc),(inc,inc));two=(inc,inc);replaced=0
def shorten(t):
    global replaced
    if t==four:replaced+=1;return two
    if pa.s.leaf(t):return t
    return tuple(shorten(x) for x in t)
pair2=shorten(pa.mac['I']);assert replaced==1
P='a'
All=lambda p:A('1',p)
AtZero=lambda p:A('3',p)
AtSucc=lambda p:A('5',p)
Impl=lambda p,r:A(A('7',p),r)
formula=E(Impl(AtZero(P),Impl(All(Impl(P,AtSucc(P))),All(P))),'9')
mac={'a':pa.mac['a'],'A':pair2,'E':(pair2,inc)}
for n in (1,3,5,7,9):mac[str(n)]=pa.sp.serial([pa.mac['Z']]+[inc]*n)
tokens=tokens_of(formula);emitter=balance([mac[x] for x in tokens]);sites=pa.s.sites(emitter)
assert pa.s.boundary(emitter)==(0,0,False)
raw=(json.dumps(sites,separators=(',',':'))+'\n').encode()
(ROOT/'predicate-induction-emitter.sites.json').write_bytes(raw)
result={'status':'ONE_AXIOM_EMITTER_ONLY_NOT_A_MACHINE','formula':formula,'constant_roles':{'1':'All, quantify fresh tuple head','3':'substitute zero for fresh tuple head','5':'substitute successor of fresh tuple head','7':'pointwise predicate implication','9':'constantly true predicate'},'macro_tokens':len(tokens),'app_constructors':sum(x=='A' for x in tokens),'equality_constructors':sum(x=='E' for x in tokens),'emitter_metrics':pa.s.metrics(emitter),'emitter_boundary':pa.s.boundary(emitter),'source_sha256':hashlib.sha256(raw).hexdigest(),'required_support':['typed function/predicate/environment syntax or guard-free all-code completion','full Boolean and equality/congruence calculus','quantification distribution/instantiation and pullback naturality','all arithmetic formulas and parameters represented','ordinary PA proof compiler and reverse extraction','whole proof enumerator/allocator/literal simulation'],'comparison_note':'Do not compare emitter DAG nodes with physical states; supporting axioms and decoder costs have not been priced.'}
(ROOT/'predicate-induction-price.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
if __name__=='__main__':pass
