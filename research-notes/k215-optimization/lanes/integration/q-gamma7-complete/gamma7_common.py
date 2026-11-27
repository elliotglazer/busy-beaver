from pathlib import Path

import hashlib,time,json

HERE=Path(__file__).resolve().parent;W=HERE.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory'

def setup(start=None):

 if start is None:start=time.monotonic()

 seed=E/'build_native_canonical_u_input_p_gamma5_outer.py';raw=seed.read_bytes();assert hashlib.sha256(raw).hexdigest()=='b0d0d563f1859a16d02c91278b51c6a9fdec601ad69f34e8fb83bddfc5c84fca'

 src=raw.decode();cut='\nstart=time.monotonic();out=None;error=None';assert src.count(cut)==1

 g={'__file__':str(seed)};exec(compile(src.split(cut)[0],str(seed),'exec'),g);g['start']=start

 sub,impa,anda,alla=g['subst'],g['impa'],g['anda'],g['alla'];F=('F',)

 I=lambda a,b:('I',a,b);Q=lambda z,a:('Q',z,a);NEG=lambda a:I(a,F);AND=lambda a,b:NEG(I(a,NEG(b)));EX=lambda z,a:NEG(Q(z,NEG(a)))

 def exbody(j,z):

  q,f=impa(j);assert f==F and q[:2]==('Q',z);b,f=impa(q[2]);assert f==F;return b

 def D(row,k):return Q(k,I(('R',1,k),('R',row,k)))

 G0=g['conjuncts'](g['COMMON'])[7];ULT=g['conjuncts'](g['midparts'][-1])[7]

 assert G0==sub(g['parse'](g['x'],7669),31,26) and ULT==g['parse'](g['d'],1427)

 assert G0[:2]==('Q',33);gd,r=impa(sub(G0[2],33,28));assert r[:2]==('Q',34)

 G1=Q(28,I(gd,Q(29,sub(r[2],34,29))))

 g28,r=alla(G1,28);g29,r=alla(r,29);PW0,C0=impa(r)

 e28,r=alla(ULT,28);e29,r=alla(r,29);PW1,C3=impa(r)

 assert (g28,g29,e28,e29)==(D(28,34),D(29,35),D(28,29),D(29,30))

 dr,ex36=anda(sub(exbody(C0,35),35,30));C1=EX(30,AND(dr,EX(31,sub(exbody(ex36,36),36,31))))

 dr,r=anda(exbody(C1,30));ds,wf0=anda(exbody(r,31));W0,F0=anda(wf0)

 er,r=anda(exbody(C3,30));es,wf1=anda(exbody(r,31));W1,F1=anda(wf1)

 assert(dr,ds,er,es)==(D(30,36),D(31,37),D(30,31),D(31,32))

 C2=EX(30,AND(er,EX(31,AND(es,wf0))))

 assert g['fv'](G0)==g['fv'](ULT)=={1,26}

 assert g['fv'](C0)==g['fv'](C1)==g['fv'](C2)==g['fv'](C3)=={1,26,28}

 assert g['fv'](PW0)==g['fv'](PW1)=={1,28,29}

 assert g['fv'](F0)==g['fv'](F1)=={1,26,28,30}

 # The existing proof packages supply exact fields, not renamed surrogates.

 def load(p,pin):

  raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;c=json.loads(raw);assert len(c['terms'])<50000;return c

 param=load(E/'native-canonical-u-input-p-gamma01-parameter-well-certificate.json','3a4b63abe90d905b1e22065bd956d9ad968142dd45959f5b1f9e178ec386a375')

 assert g['parse'](param,param['templates'][-1]['output'])==I(PW1,PW0)

 output=load(E/'native-canonical-u-input-p-gamma5-well-certificate.json','efc3fc85bab02ec7bebf994323d16122f2e8fc50ac7f418cedf74dff7b7daeca')

 assert g['parse'](output,output['templates'][-1]['output'])==I(W0,W1)

 g.update({k:v for k,v in locals().items()if k in ['G0','ULT','G1','PW0','PW1','C0','C1','C2','C3','W0','W1','F0','F1','wf0','wf1','g28','g29','e28','e29','dr','ds','er','es']})

 g.update(astI=I,astQ=Q,astAND=AND,astEX=EX,exbody=exbody,astD=D)

 oldT,oldnode=g['T'],g['node']

 def cappedT(*a):

  assert time.monotonic()-start<18 and len(g['terms'])<50000,'time/term cap';return oldT(*a)

 def cappednode(*a):

  assert time.monotonic()-start<18 and len(g['nodes'])<50000,'time/node cap';return oldnode(*a)

 g.update(T=cappedT,node=cappednode)

 return g


