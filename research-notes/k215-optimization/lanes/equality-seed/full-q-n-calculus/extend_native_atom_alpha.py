"""Compact native first-slot and diagonal alpha certificates; no tree unfolding."""
from pathlib import Path
from functools import lru_cache
import ast,json,hashlib
from datetime import datetime,timezone
ROOT=Path(__file__).resolve().parents[3]
L=ROOT/'lanes/logical-basis/bb195-metatheory'
raw=(L/'native-atom-alpha-certificate.json').read_bytes()
PARENT='651d85d614c0a98e5a39c0b96d82d301ab79b9bc4ba72a7d277019a924082bb1'
assert hashlib.sha256(raw).hexdigest()==PARENT
base=json.loads(raw)
producer=(L/'native-atom-alpha.py').read_bytes()
assert hashlib.sha256(producer).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
# Load only reusable function definitions: no old producer top-level code runs.
module=ast.parse(producer)
terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']}
nodes=[];ni={};hypid=0
exec(compile(ast.Module(body=[n for n in module.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(L/'native-atom-alpha.py'),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
old_ax=ax

def ax(k,*a):
    if k=='H3':
        i,d,j=a
        return node('H3',a,I(R(i,d),I(E(i,j),R(j,d))))
    return old_ax(k,*a)

def mem_left(i,j,d):
    return mp(call('exchange',R(i,d),E(i,j),R(j,d)),ax('H3',i,d,j))

def atom(slot,a,x):
    if slot=='first':return R(x,a)
    if slot=='diagonal':return R(x,x)
    raise AssertionError(slot)

def vac(slot,a,x,q):
    return mem_vac(x,a,q) if slot=='first' else mem_vac(x,x,q)

def transport(slot,a,x,y):
    # Produce E(y,x)->(atom(x)->atom(y)) with native H3/H4 and SYM only.
    if slot=='first':return compose(ax('SYM',y,x),mem_left(x,y,a))
    he=hyp(E(x,y));hm=hyp(R(x,x))
    left=mp(mp(mem_left(x,y,x),he),hm)
    both=mp(mp(ax('H4',x,y,y),he),left)
    direct=abstract(he,abstract(hm,both))
    assert nodes[direct][2]==I(E(x,y),I(R(x,x),R(y,y)))
    return compose(ax('SYM',y,x),direct)

def specialization(slot,a,x,y):
    A=atom(slot,a,x);B=atom(slot,a,y);e=E(y,x)
    h=hyp(Q(x,A))
    hs=mp(call('exchange',e,A,B),transport(slot,a,x,y))
    under=forall_mp(x,h,gen(x,hs))
    return abstract(h,exists_elim(x,e,B,vac(slot,a,y,x),under,ax('H5',x,y)))

def alpha_slot(slot,a,x,y):
    A=atom(slot,a,x)
    paid=compose(lift(x,vac(slot,a,x,y)),ax('H2',x,y,A))
    return compose(paid,lift(y,specialization(slot,a,x,y)))

added=[];roots=[]
a,x,y=[T('VAR','atomSlots',v) for v in ('a','x','y')]
for slot in ('first','diagonal'):
    params=(a,x,y) if slot=='first' else (x,y)
    ne=[[a,x],[a,y],[x,y]] if slot=='first' else [[x,y]]
    for direction in ('Forward','Reverse'):
        xx,yy=(x,y) if direction=='Forward' else (y,x)
        p=alpha_slot(slot,a,xx,yy)
        assert nodes[p][2]==I(Q(xx,atom(slot,a,xx)),Q(yy,atom(slot,a,yy)))
        name=slot+'AtomAlpha'+direction
        added.append(export(name,params,p,ne));roots.append(name)
# The x=y branch is a direct identity, with no a!=x restriction.
name='firstAtomSameBinder'
added.append(export(name,(a,x),identity(Q(x,R(x,a)))));roots.append(name)
name='diagonalAtomSameBinder'
added.append(export(name,(x,),identity(Q(x,R(x,x)))));roots.append(name)
cert={'format':'finite-native-atom-slots-v1','terms':terms,'templates':base['templates']+added,'roots':roots,'parent_certificate_sha256':PARENT,'source_pin':base['source_pin'],'meaning':base['meaning']}
out=Path(__file__).with_name('native-atom-slots-certificate.json')
data=(json.dumps(cert,separators=(',',':'))+'\n').encode();out.write_bytes(data)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'GENERATED_CLOSED_NATIVE_ATOM_SLOTS','certificate_sha256':hashlib.sha256(data).hexdigest(),'certificate_bytes':len(data),'term_nodes':len(terms),'new_builder_nodes':len(nodes),'roots':{s['name']:{'rows':len(s['proof']),'guards':s['guards'],'disequalities':s['disequalities']}for s in added},'scope':'Producer typechecked; needs separate replay/review. No expanded native proof tree generated.'}
Path(__file__).with_name('native-atom-slots-generation.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
