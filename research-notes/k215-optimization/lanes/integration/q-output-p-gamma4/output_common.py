"""Exact output-P GammaINDEX interfaces, rebuilt from full U/P source ancestry."""
from pathlib import Path
import hashlib,json,time
HERE=Path(__file__).resolve().parent;W=HERE.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory'
INDEX=4
KEYS='A Z Za Am Wi Wc Fi Fc payload_i payload_c di30 di31 dc30 dc31'.split()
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
 original=8711;target=2327
 common=sub(cp[-1],33,28);assert sub(common,34,29)==common
 A=g['conjuncts'](ip[-1])[4];Z=g['conjuncts'](common)[4]
 assert A==g['parse'](g['d'],target)and Z==sub(g['parse'](g['x'],original),33,28)
 assert g['fv'](A)==g['fv'](Z)=={1,28}
 dc30,r=anda(sub(exbody(Z,35),35,30));Za=EX(30,AND(dc30,EX(31,sub(exbody(r,36),36,31))))
 di30,r=anda(exbody(A,30));di31,payload_i=anda(exbody(r,31));Wi,Fi=anda(payload_i)
 dc30,r=anda(exbody(Za,30));dc31,payload_c=anda(exbody(r,31));Wc,Fc=anda(payload_c)
 Am=EX(30,AND(dc30,EX(31,AND(dc31,payload_i))))
 assert[di30,di31,dc30,dc31]==[D(*q)for q in[(30,31),(31,32),(30,36),(31,37)]]
 assert g['fv'](Wi)==g['fv'](Wc)=={1,30,31}
 assert g['fv'](Fi)==g['fv'](Fc)=={1,28,30}
 R=lambda x,y:('R',x,y);IFF=lambda x,y:AND(I(x,y),I(y,x))
 NB=lambda x,y:AND(Q(4096,IFF(R(x,4096),R(y,4096))),Q(4096,IFF(R(4096,x),R(4096,y))))
 stats={'apps':[],'wells':[],'domains':[],'neighborhoods':0}
 def domain_check(j,v):
  assert j[0]=='Q';k=j[1];assert k not in(1,v)and j[2]==I(R(1,k),R(v,k));stats['domains'].append([v,k])
 def ad(j,blocked):
  assert j[0]=='Q';v=j[1];assert v not in blocked;dd,b=impa(j[2]);domain_check(dd,v);return v,b
 def ed(j,blocked):
  q,ff=impa(j);assert ff==F and q[0]=='Q';v=q[1];assert v not in blocked;dd,b=anda(exbody(j,v));domain_check(dd,v);return v,b
 def nb(j,x,y):assert 4096 not in(1,x,y)and j==NB(x,y);stats['neighborhoods']+=1
 def sing(j,x,p,blocked):
  k,b=ad(j,blocked|{1,x,p});lr,rl=anda(b);mem,n=impa(lr);assert mem==R(p,k)and rl==I(n,mem);nb(n,k,x)
 def dbl(j,x,y,p,blocked):
  k,b=ad(j,blocked|{1,x,y,p});lr,rl=anda(b);mem,n=impa(lr);assert mem==R(p,k)and rl==I(n,mem)
  na,bb=impa(n);aa,ff=impa(na);assert ff==F;nb(aa,k,x);nb(bb,k,y)
 def pair(j,x,y,p,blocked):
  ss,b=ed(j,blocked|{1,x,y,p});tt,b=ed(b,blocked|{1,x,y,p,ss});a,b=anda(b);c,dd=anda(b);bound=blocked|{p,ss,tt}
  sing(a,x,ss,bound);dbl(c,x,y,tt,bound);dbl(dd,ss,tt,p,bound)
 def app(j,row,x,y,blocked):
  p,b=ed(j,blocked|{1,row,x,y});aa,bb=anda(b);assert aa==R(row,p);pair(bb,x,y,p,blocked|{row,p});stats['apps'].append([row,x,y])
 def well(j,row,supp):
  p,b=ad(j,{1,row,supp});xx,b=ad(b,{1,row,supp,p});yy,b=ad(b,{1,row,supp,p,xx});pre,post=impa(b);mem,pr=anda(pre)
  assert mem==R(row,p)and post==AND(R(supp,xx),R(supp,yy));pair(pr,xx,yy,p,{row,supp,p,xx,yy});stats['wells'].append([row,supp])
 well(Wi,30,31);well(Wc,30,31)
 for f,x,y in[(Fi,32,33),(Fc,37,38)]:
  dx,r=alla(f,x);dy,body=alla(r,y);domain_check(dx,x);domain_check(dy,y)
  lr,rl=anda(body);out,rhs=impa(lr);assert rl==I(rhs,out);source,neighborhood=anda(rhs)
  assert source==sub(out,30,28);nb(neighborhood,x,y)
  app(out,30,x,y,{28,30,31,x,y});app(source,28,x,y,{28,30,31,x,y})
 g.update({k:v for k,v in locals().items()if k in KEYS});g.update(astI=I,astQ=Q,astAND=AND,astEX=EX,astD=D,grammar_stats=stats,source_positions={'clause_index':4,'canonical_output_P':9292,'intermediate_output_P':2923,'canonical_P0':9286,'intermediate_P0':2917,'original_canonical_clause':original,'intermediate_clause':target,'ambient_substitution':[33,28],'support_substitution_identity':[34,29]})
 oldT,oldnode=g['T'],g['node']
 def cappedT(*a):assert time.monotonic()-start<18 and len(g['terms'])<50000;return oldT(*a)
 def cappednode(*a):assert time.monotonic()-start<18 and len(g['nodes'])<50000;return oldnode(*a)
 g.update(T=cappedT,node=cappednode);return g
