"""Exact source setup for forward output PT Gamma7; no proof claimed here."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import ast,copy,json,hashlib,time
OUT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes\q-machine\viable-alternative');W=OUT.parents[2]
seed=OUT/'build_native_u_ps_gamma4_reverse.py';assert hashlib.sha256(seed.read_bytes()).hexdigest()=='196057688cf34a478e646c1e8eec00665d31eda2c0d2ae9effcc4c831f0641af'
g={'__file__':str(seed)};exec(compile(seed.read_text(encoding='utf-8-sig').split('\ntry:\n')[0],str(seed),'exec'),g)
start=time.monotonic();g['start']=start;g['START']=start;g['steps'].clear();S,O=g['source'],g['old']
INTAKEPIN='0a11951069c2408f37152265e335a2f85fd4272d8bb928bac1f4943c5f1436af';UPIN='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
intake=load(W/'lanes/logical-basis/bb195-metatheory/forward-output-pt-exact-intake.json',INTAKEPIN);U=load(OUT/'native-old-u-four-outer-linked-certificate.json',UPIN)
np=g['pfields'](S,13164);op=g['pfields'](U,1214)
assert np['labels']==[28,29]and np['P0']==13158 and np['Gamma'][7]==12862
assert op['labels']==[17,20]and g['parse'](U,op['P0'])==g['parse'](O,7385)
assert g['parse'](U,1214)==g['parse'](U,U['definitions']['AlignedOldPT'])==g['subst'](g['parse'](O,7457),42,26)
old=g['subst'](g['parse'](U,op['Gamma'][7]),17,28);new=g['parse'](S,12862)
full=g['subst'](g['parse'](U,op['P0']),17,28)
at=full
for _ in range(7):_,at=g['both_ast'](at)
assert g['both_ast'](at)[0]==old==g['subst'](g['parse'](O,7015),17,28)
assert g['fv'](old)==g['fv'](new)=={1,28}
assert old==g['parse'](intake,intake['clauses'][7]['old_common_conjunct'])and new==g['parse'](intake,intake['clauses'][7]['actual_conjunct'])
assert full==g['parse'](intake,intake['roots']['old_common_P0'])and intake['whole_capture_events']==[[17,28,28,101]]and intake['clauses'][7]['capture_events']==[]
F=('F',);I=lambda a,b:('I',a,b);N=lambda a:I(a,F);And=lambda a,b:N(I(a,N(b)));Q=lambda x,a:('Q',x,a);R=lambda x,y:('R',x,y)
D=lambda x:Q(2,I(R(1,2),R(x,2)));All=lambda x,a:Q(x,I(D(x),a));ExD=lambda x,a:N(Q(x,N(And(D(x),a))))
def parts(a,labels):
 ar,sr,tr,ts,x,y=labels
 def ad(j,z):assert j[:2]==('Q',z)and j[2][0]=='I';return j[2][1:]
 def ex(j,z):assert j[0]=='I'and j[2]==F and j[1][:2]==('Q',z);b=j[1][2];assert b[0]=='I'and b[2]==F;return g['both_ast'](b[1])
 da,j=ad(a,ar);ds,j=ad(j,sr);assert j[0]=='I';well,j=j[1:];dt,j=ex(j,tr);dst,j=ex(j,ts);wt,fil=g['both_ast'](j)
 dx,j=ad(fil,x);dy,matrix=ad(j,y);f,b=g['both_ast'](matrix);assert f[0]==b[0]=='I';at,meet=f[1:];assert b[1:]==(meet,at);r,param=g['both_ast'](meet)
 assert g['fv'](at)=={1,tr,x,y}and g['fv'](r)=={1,28,x,y}and g['fv'](param)=={1,ar,y}
 return {'WellParam':well,'WellOutput':wt,'Filter':fil,'Matrix':matrix,'AppT':at,'AppR':r,'ParameterApp':param}
pa=parts(old,(12,21,22,23,6,7));pb=parts(new,(30,31,32,33,34,35))
assert 6 not in g['fv'](pa['ParameterApp']) and 7 in g['fv'](pa['ParameterApp'])
assert 34 not in g['fv'](pb['ParameterApp']) and 35 in g['fv'](pb['ParameterApp'])
wp=g['subst'](g['subst'](pa['WellParam'],12,30),21,31)
wo=g['subst'](g['subst'](pa['WellOutput'],22,32),23,33)
fil=g['subst'](g['subst'](pa['Filter'],22,32),12,30)
assert fil[:2]==('Q',6)
fil=Q(34,g['subst'](fil[2],6,34));d,inside=fil[2][1:];assert inside[:2]==('Q',7)
fil=Q(34,I(d,Q(35,g['subst'](inside[2],7,35))))
middle=All(30,All(31,I(wp,ExD(32,ExD(33,And(wo,fil))))))
pm=parts(middle,(30,31,32,33,34,35))
assert pm['WellParam']==wp and pm['WellOutput']==wo and pm['Filter']==fil
assert 6 in g['labs'](wp)and 7 in g['labs'](wp)and 6 in g['labs'](wo)and 7 in g['labs'](wo)
assert pb['WellOutput']==g['parse'](S,11618)and pb['WellParam']==g['parse'](S,10861)
outer_binders={12:30,21:31,22:32,23:33};filter_members={6:34,7:35}
