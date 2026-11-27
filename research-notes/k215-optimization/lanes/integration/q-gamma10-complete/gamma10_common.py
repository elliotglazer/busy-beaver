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
 G0=g['conjuncts'](g['COMMON'])[10];ULT=g['conjuncts'](g['midparts'][-1])[10]
 assert G0==sub(g['parse'](g['x'],8048),31,26)and ULT==g['parse'](g['d'],1806)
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
 # Parse the complete expanded filter, including the neighborhood factor.
 class Read:
  def neg(self,a):
   b,f=im(a);assert f==F;return b
  def iff(self,a):
   left,right=an(a);x,y=im(left);assert im(right)==(y,x);return x,y
  def q(self,a):
   assert a[0]=='Q';return a[1],a[2]
  def r(self,a,x,y):assert a==('R',x,y)
  def dom(self,a,r):
   p,b=self.q(a);assert p not in(1,r);a,b=im(b);self.r(a,1,p);self.r(b,r,p)
  def alld(self,a):
   v,b=self.q(a);d,b=im(b);self.dom(d,v);return v,b
  def exd(self,a):
   v,b=self.q(self.neg(a));d,b=an(self.neg(b));self.dom(d,v);return v,b
  def nb(self,a,x,y):
   left,right=an(a);p,left=self.q(left);q,right=self.q(right);assert p==q==4096 and p not in(x,y)
   a,b=self.iff(left);self.r(a,x,p);self.r(b,y,p)
   a,b=self.iff(right);self.r(a,p,x);self.r(b,p,y)
  def sing(self,a,x,s):
   v,b=self.alld(a);assert v not in(1,x,s);a,b=self.iff(b);self.r(a,s,v);self.nb(b,v,x)
  def dbl(self,a,x,y,s):
   v,b=self.alld(a);assert v not in(1,x,y,s);a,b=self.iff(b);self.r(a,s,v);a,b=im(b);self.nb(self.neg(a),v,x);self.nb(b,v,y)
  def pair(self,a,x,y,p):
   s,a=self.exd(a);t,a=self.exd(a);assert s!=t and not({s,t}&{1,x,y,p})
   a,b=an(a);b,c=an(b);self.sing(a,x,s);self.dbl(b,x,y,t);self.dbl(c,s,t,p)
  def app(self,a,r,x,y):
   p,b=self.exd(a);assert p not in(1,r,x,y);a,b=an(b);self.r(a,r,p);self.pair(b,x,y,p)
 rd=Read();filter_roles=[]
 for f,x,y,z in [(F0,39,40,41),(F1,34,35,36)]:
  xx,b=rd.alld(f);yy,b=rd.alld(b);assert(xx,yy)==(x,y)
  out,rhs=rd.iff(b);source,rest=an(rhs);nb,exists=an(rest);zz,payload=rd.exd(exists);assert zz==z
  first_edge,second_edge=an(payload)
  rd.app(out,32,x,y);rd.app(source,26,x,y);rd.nb(nb,x,y)
  rd.app(first_edge,28,x,z);rd.app(second_edge,30,x,z)
  filter_roles.append({'members':[x,y],'existential':z,'output':32,'source':26,'first_edge':[28,x,z],'second_edge':[30,x,z],'neighborhood_factor':True})
 # Existing Gamma2 Well components must match the complete formulas exactly.
 for name,pin,A,B in [
  ('second_well','065db483424f0429429b064492e6bf85256c0c898cfead71dbe12d1a1899bd78',WB1,WB0),
  ('output_well','e6325ebd26047f79c88d5fc886314a6e3c0ac9033fe7b0f5cc3aeb1b8301ffff',W0,W1)]:
  p=W/('lanes/integration/q-gamma2-complete/native-gamma2-'+name+'-certificate.json')
  raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
  c=json.loads(raw);assert len(c['terms'])<50000 and g['parse'](c,c['templates'][-1]['output'])==I(A,B)
 g['filter_roles']=filter_roles
 param=E/'native-canonical-u-input-p-gamma01-parameter-well-certificate.json'
 raw=param.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()=='3a4b63abe90d905b1e22065bd956d9ad968142dd45959f5b1f9e178ec386a375'
 pc=json.loads(raw);assert g['parse'](pc,pc['templates'][-1]['output'])==I(WA1,WA0)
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
