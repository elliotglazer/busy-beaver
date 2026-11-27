"""Exact output-P GammaINDEX interfaces, rebuilt from full U/P source ancestry."""
from pathlib import Path
import hashlib,json,time
HERE=Path(__file__).resolve().parent;W=HERE.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory'
INDEX=1
KEYS='A Z Zp Ci Cm Ca Cc PWi PWc Wi Wc Fi Fc payload_i payload_c di30 di31 dc30 dc31 di32 di33 dc32 dc33'.split()
def setup(start):
 seed=E/'build_native_canonical_u_input_p_gamma5_outer.py';raw=seed.read_bytes();assert hashlib.sha256(raw).hexdigest()=='b0d0d563f1859a16d02c91278b51c6a9fdec601ad69f34e8fb83bddfc5c84fca'
 cut='\nstart=time.monotonic();out=None;error=None';text=raw.decode();assert text.count(cut)==1
 g={'__file__':str(seed)};exec(compile(text.split(cut)[0],str(seed),'exec'),g);g['start']=start
 intake=W/'lanes/integration/q-canonical-output-p-intake/output-p-intake.json';raw=intake.read_bytes();assert hashlib.sha256(raw).hexdigest()=='2be21faced617af54569fff9584de5d31241d98400f58a3d39c558d334b7f2aa';info=json.loads(raw)
 node=g['parse'](g['x'],9457)
 for side in info['canonical_C1_to_U_path']:
  assert side in(1,2)and node[0]in('I','Q');node=node[side]
 assert node==g['NEWU']
 canonP=g['new'][7];interP=g['old'][7]
 assert canonP==g['parse'](g['x'],9292)and interP==g['parse'](g['d'],2923)
 cp=g['p_parts'](canonP);ip=g['p_parts'](interP);assert cp[:2]==(33,34)and ip[:2]==(28,29)
 assert cp[-1]==g['parse'](g['x'],9286)and ip[-1]==g['parse'](g['d'],2917)
 sub=g['subst'];impa=g['impa'];anda=g['anda'];alla=g['alla'];F=('F',)
 I=lambda a,b:('I',a,b);Q=lambda v,a:('Q',v,a);NEG=lambda a:I(a,F);AND=lambda a,b:NEG(I(a,NEG(b)));EX=lambda v,a:NEG(Q(v,NEG(a)))
 def exbody(a,v):
  q,f=impa(a);assert f==F and q[:2]==('Q',v);b,f=impa(q[2]);assert f==F;return b
 def D(v,p):return Q(p,I(('R',1,p),('R',v,p)))
 original=[8354,8386][INDEX];target=[1957,1989][INDEX]
 A=g['conjuncts'](ip[-1])[INDEX];Z=sub(g['conjuncts'](cp[-1])[INDEX],33,28)
 assert A==g['parse'](g['d'],target)and Z==sub(g['parse'](g['x'],original),33,28)
 assert sub(Z,34,29)==Z and g['fv'](A)==g['fv'](Z)=={1,28}
 assert Z[:2]==('Q',35);d,r=impa(sub(Z[2],35,30));assert r[:2]==('Q',36)
 Zp=Q(30,I(d,Q(31,sub(r[2],36,31))))
 di30,r=alla(A,30);di31,r=alla(r,31);PWi,Ci=impa(r)
 dc30,r=alla(Zp,30);dc31,r=alla(r,31);PWc,Cc=impa(r)
 dc32,r=anda(sub(exbody(Cc,37),37,32));Ca=EX(32,AND(dc32,EX(33,sub(exbody(r,38),38,33))))
 di32,r=anda(exbody(Ci,32));di33,payload_i=anda(exbody(r,33));Wi,Fi=anda(payload_i)
 dc32,r=anda(exbody(Ca,32));dc33,payload_c=anda(exbody(r,33));Wc,Fc=anda(payload_c)
 Cm=EX(32,AND(dc32,EX(33,AND(dc33,payload_i))))
 assert[di30,di31,dc30,dc31,di32,di33,dc32,dc33]==[D(*q)for q in[(30,31),(31,32),(30,36),(31,37),(32,33),(33,34),(32,38),(33,39)]]
 assert g['fv'](PWi)==g['fv'](PWc)=={1,30,31}
 assert g['fv'](Wi)==g['fv'](Wc)=={1,32,33}
 assert g['fv'](Fi)==g['fv'](Fc)=={1,28,30,32}
 for f,x,y in[(Fi,34,35),(Fc,39,40)]:
  dx,r=alla(f,x);dy,body=alla(r,y);assert dx==D(x,x+1)and dy==D(y,y+1)
  lr,rl=anda(body);out,rhs=impa(lr);assert impa(rl)==(rhs,out);source,param=anda(rhs)
  assert source==sub(out,32,28)
  if INDEX==1:param,falsity=impa(param);assert falsity==F
  assert param==sub(out,32,30)
 g.update({k:v for k,v in locals().items()if k in KEYS});g.update(astI=I,astQ=Q,astAND=AND,astEX=EX,astD=D,source_positions={'clause_index':INDEX,'canonical_output_P':9292,'intermediate_output_P':2923,'canonical_P0':9286,'intermediate_P0':2917,'original_canonical_clause':original,'intermediate_clause':target,'ambient_substitution':[33,28],'support_substitution_identity':[34,29]})
 oldT,oldnode=g['T'],g['node']
 def cappedT(*a):assert time.monotonic()-start<18 and len(g['terms'])<50000;return oldT(*a)
 def cappednode(*a):assert time.monotonic()-start<18 and len(g['nodes'])<50000;return oldnode(*a)
 g.update(T=cappedT,node=cappednode);return g
