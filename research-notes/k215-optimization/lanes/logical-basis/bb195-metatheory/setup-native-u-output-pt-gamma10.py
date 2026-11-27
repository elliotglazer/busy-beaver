"""Exact forward output-PT Gamma10 source and bounded alpha targets."""
from pathlib import Path
from functools import lru_cache
import hashlib,json,ast
HERE=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes\k-schema\viable-alternative');W=HERE.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';QM=W/'lanes/q-machine/viable-alternative'
seed=HERE/'build_native_actual_c1_compose_output.py';assert hashlib.sha256(seed.read_bytes()).hexdigest()=='047567bd1289c4c2d2da0c25e7ee03a1423386fdaa9c6005ef7631af3da18f1a';g={'__file__':str(seed)};exec(compile(seed.read_text().split('\ntry:\n')[0],str(seed),'exec'),g)
IP='0a11951069c2408f37152265e335a2f85fd4272d8bb928bac1f4943c5f1436af';AP='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535';OP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
intake=g['load'](M/'forward-output-pt-exact-intake.json',IP);paid=g['load'](QM/'native-old-u-four-outer-linked-certificate.json',AP);witness=g['load'](HERE/'native-c2-whole-witness-coordinate-certificate.json',OP);source=g['source']
helper=M/'setup-native-c1-gamma10.py';assert hashlib.sha256(helper.read_bytes()).hexdigest()=='3ac8cd4c1fbad1717d8e0c1d069ec4d8d3aed8415ed90888b69b6eab50cccee7'
ns=ast.parse(helper.read_text());F=('F',)
exec(compile(ast.Module(body=[n for n in ns.body if isinstance(n,ast.FunctionDef) and n.name in('clauses','arr','both','allD','exD','fields')],type_ignores=[]),str(helper),'exec'),globals())
full=g['subst'](g['parse'](witness,7385),17,28);assert full==g['parse'](intake,intake['roots']['old_common_P0'])
old=g['parse'](intake,intake['clauses'][10]['old_common_conjunct']);new=g['parse'](source,13128)
assert intake['clauses'][10]['raw_old_source_id']==7355 and intake['clauses'][10]['actual_source_id']==13128
assert old==g['subst'](g['parse'](witness,7355),17,28) and new==g['parse'](intake,intake['clauses'][10]['actual_conjunct'])
a=full
for _ in range(10):_,a=both(a)
assert a==old and g['fv'](old)==g['fv'](new)=={1,28}
assert intake['whole_capture_events']==[[17,28,28,101]] and intake['clauses'][10]['capture_events']==[]
oldfields=fields(old,(24,25,26,27,22,23,6,7,30));newfields=fields(new,(30,31,32,33,34,35,36,37,38))
assert oldfields['Nb']==g['nb'](100,6,7) and newfields['Nb']==g['nb'](4096,36,37)
assert g['fv'](oldfields['EdgeB'])=={1,26,6,30} and g['fv'](newfields['EdgeB'])=={1,32,36,38}
assert g['fv'](oldfields['EdgeA'])=={1,24,6,30} and g['fv'](newfields['EdgeA'])=={1,30,36,38}
ren={24:30,25:31,26:32,27:33,22:34,23:35};changes={}
@lru_cache(None)
def move(a):
 if a[0]in('F','R'):return a
 if a[0]=='I':return ('I',move(a[1]),move(a[2]))
 x,b=a[1:];y=ren.get(x,x)
 if x!=y:assert y not in g['fv'](b)-{x};changes[x]=changes.get(x,0)+1;b=g['subst'](b,x,y)
 return ('Q',y,move(b))
middle=move(old);assert changes=={x:1 for x in ren};mf=fields(middle,(30,31,32,33,34,35,6,7,101));assert g['fv'](middle)=={1,28}
# A24->30 genuinely captures inner30; native alpha pays its fresh101 branch.
assert g['fv'](mf['EdgeB'])=={1,32,6,101} and g['fv'](mf['EdgeA'])=={1,30,6,101}
member_changes={}
@lru_cache(None)
def movefilter(a):
 if a[0]in('F','R'):return a
 if a[0]=='I':return ('I',movefilter(a[1]),movefilter(a[2]))
 x,b=a[1:];y={6:36,7:37,101:38}.get(x,x)
 if x!=y:assert y not in g['fv'](b)-{x};member_changes[x]=member_changes.get(x,0)+1;b=g['subst'](b,x,y)
 return ('Q',y,movefilter(b))
filterpartial=movefilter(mf['Filter']);assert member_changes=={6:1,7:1,101:1}
@lru_cache(None)
def replacefil(a):
 if a==mf['Filter']:return filterpartial
 if a[0]in('F','R'):return a
 if a[0]=='I':return ('I',replacefil(a[1]),replacefil(a[2]))
 return ('Q',a[1],replacefil(a[2]))
membermiddle=replacefil(middle);mmf=fields(membermiddle,(30,31,32,33,34,35,36,37,38));assert mmf['Filter']==filterpartial
assert g['fv'](filterpartial)==g['fv'](mf['Filter'])=={1,28,30,32,34}
