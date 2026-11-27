from pathlib import Path
import hashlib,time,json
HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory'
def setup(start):
 seed=E/'build_native_canonical_u_input_p_gamma5_outer.py'
 assert hashlib.sha256(seed.read_bytes()).hexdigest()=='b0d0d563f1859a16d02c91278b51c6a9fdec601ad69f34e8fb83bddfc5c84fca'
 text=seed.read_text();cut='\nstart=time.monotonic();out=None;error=None';assert text.count(cut)==1
 g={'__file__':str(seed)};exec(compile(text.split(cut)[0],str(seed),'exec'),g);g['start']=start
 I=lambda a,b:('I',a,b);Q=lambda z,a:('Q',z,a);F=('F',);NEG=lambda a:I(a,F)
 AND=lambda a,b:NEG(I(a,NEG(b)));EX=lambda z,a:NEG(Q(z,NEG(a)))
 D=lambda row,probe:Q(probe,I(('R',1,probe),('R',row,probe)))
 im,an,al,sub=g['impa'],g['anda'],g['alla'],g['subst']
 def pairalpha(A,x,y,z,w):
  assert A[:2]==('Q',x)
  d,b=im(sub(A[2],x,z));assert b[:2]==('Q',y)
  return Q(z,I(d,Q(w,sub(b[2],y,w))))
 def exbody(A,z):
  q,f=im(A);assert f==F and q[:2]==('Q',z);b,f=im(q[2]);assert f==F;return b
 G0=g['conjuncts'](g['COMMON'])[3];ULT=g['conjuncts'](g['midparts'][-1])[3]
 assert G0==sub(g['parse'](g['x'],7476),31,26)and ULT==g['parse'](g['d'],1132)
 G1=pairalpha(G0,33,34,28,29)
 d28,b=al(G1,28);d29,b=al(b,29);WA0,S0=im(b)
 S1=pairalpha(S0,35,36,30,31)
 d30,b=al(S1,30);d31,b=al(b,31);WB0,C0=im(b)
 e28,b=al(ULT,28);e29,b=al(b,29);WA1,S3=im(b)
 e30,b=al(S3,30);e31,b=al(b,31);WB1,C3=im(b)
 dr,inner=an(sub(exbody(C0,37),37,32))
 C1=EX(32,AND(dr,EX(33,sub(exbody(inner,38),38,33))))
 dr,b=an(exbody(C1,32));ds,wf0=an(exbody(b,33));W0,F0=an(wf0)
 er,b=an(exbody(C3,32));es,wf1=an(exbody(b,33));W1,F1=an(wf1)
 C2=EX(32,AND(er,EX(33,AND(es,wf0))))
 assert[d28,d29,d30,d31,e28,e29,e30,e31,dr,ds,er,es]==[D(*v)for v in [(28,34),(29,35),(30,36),(31,37),(28,29),(29,30),(30,31),(31,32),(32,38),(33,39),(32,33),(33,34)]]
 assert g['fv'](G0)==g['fv'](ULT)=={1,26}
 # Full AND filter, with the source relation outside the parameter conjunction.
 for f,x,y in [(F0,39,40),(F1,34,35)]:
  dx,b=al(f,x);dy,b=al(b,y);assert dx==D(x,x+1)and dy==D(y,y+1)
  lr,rl=an(b);out,rhs=im(lr);rhs2,out2=im(rl);assert rhs==rhs2 and out==out2
  source,conj=an(rhs);pa,pb=an(conj)
  assert sub(out,32,26)==source and sub(out,32,28)==pa and sub(out,32,30)==pb
 param=E/'native-canonical-u-input-p-gamma01-parameter-well-certificate.json'
 raw=param.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()=='3a4b63abe90d905b1e22065bd956d9ad968142dd45959f5b1f9e178ec386a375'
 pc=json.loads(raw);assert g['parse'](pc,pc['templates'][-1]['output'])==I(WA1,WA0)
 for mode,ante,con,pin in [
  ('second_well',WB1,WB0,'065db483424f0429429b064492e6bf85256c0c898cfead71dbe12d1a1899bd78'),
  ('output_well',W0,W1,'e6325ebd26047f79c88d5fc886314a6e3c0ac9033fe7b0f5cc3aeb1b8301ffff')]:
  p=HERE.parent/'q-gamma2-complete'/('native-gamma2-'+mode+'-certificate.json')
  raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
  q=json.loads(raw);assert g['parse'](q,q['templates'][-1]['output'])==I(ante,con)
 names=['G0','G1','ULT','S0','S1','S3','WA0','WA1','WB0','WB1','C0','C1','C2','C3','W0','W1','F0','F1','wf0','wf1','d28','d29','d30','d31','e28','e29','e30','e31','dr','ds','er','es']
 vals=locals().copy();g.update({n:vals[n]for n in names});g['definition_names']=names
 oldT,oldnode=g['T'],g['node']
 def cappedT(*a):
  assert time.monotonic()-start<18 and len(g['terms'])<50000,'time/term cap'
  return oldT(*a)
 def cappednode(*a):
  assert time.monotonic()-start<18 and len(g['nodes'])<50000,'time/node cap'
  return oldnode(*a)
 g.update(T=cappedT,node=cappednode,astI=I,astEX=EX,astAND=AND,astD=D)
 return g
