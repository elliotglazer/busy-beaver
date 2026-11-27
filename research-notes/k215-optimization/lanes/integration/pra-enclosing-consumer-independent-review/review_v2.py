"""Independent conventional enclosing packet consumer review. No native replay."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
OUT=HERE/'receipt-v2.json';assert not OUT.exists();inputs={};report={'utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(Path(__file__))}
def budget():assert time.monotonic()-START<24.5,'bounded source review cap'
def load(path,pin):
 p=W/path;raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin and len(raw)<3*1048576
 d=json.loads(raw);assert len(d.get('terms',[]))<50000;inputs[path]={'sha256':pin,'bytes':len(raw),'terms':len(d.get('terms',[]))};return d
def pintext(path,pin):
 p=W/path;assert sha(p)==pin and p.stat().st_size<3*1048576;inputs[path]={'sha256':pin,'bytes':p.stat().st_size};return p.read_text(encoding='utf-8-sig')
def run():
 K='lanes/k-schema/viable-alternative/';C='lanes/integration/q-old-u-enclosing-route-audit/pra-enclosing-consumer/'
 proof=pintext(C+'pra-enclosing-consumer-proof.txt','ee923023421d4f8d0761d5dc4f150984edae760ec2fe2af7fc8d6b91b2c06a19')
 program=load(C+'packet-function-program-v2.json','0808674b461a6cadbd5eb15d01a70f4c718a7d66c86841353644f7c67de41552')
 provenance=load(C+'source-interface-check-v2.json','0d32e2a57c7a1f29876efebfb667369a0aacd71ec32f7abae22fa946e124a789')
 for path,pin in provenance['pins'].items():pintext(path,pin)
 X=load(K+'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')
 C1=load(K+'native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86')
 PART=load(K+'native-c1-partial-canonical-same-witness-linked-certificate.json','7469e9f8642fec4f0ffbef9eec5d306eb18c22f73e5b283ddab354ac1af3d4df')
 C2=load(K+'native-full-c2-constant-linked-certificate.json','fb3c965e6c0a4be7024f5d95c846a89a5902eb3c39fdcb6fb2489a7d2c6cc57a')
 C3=load(K+'native-c3-whole-witness-coordinate-certificate.json','cbfbe4a088cc0a1b9f44805953fd80bfd9ab24bf8321e9ebe2c645d6b5682e44')
 L=load(K+'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c')
 # Independent iterative raw DAG reader, with no producer source/helper import.
 terms=[];pool={}
 def node(*row):
  if row not in pool:pool[row]=len(terms);terms.append(row)
  assert len(terms)<50000
  return pool[row]
 def reader(doc):
  memo={}
  def get(root):
   todo=[(root,False)]
   while todo:
    j,ready=todo.pop()
    if j in memo:continue
    assert type(j)is int and 0<=j<len(doc['terms']);r=doc['terms'][j]
    if r[0]=='NUM':assert len(r)==2 and type(r[1])is int and r[1]>0;memo[j]=node(*r);continue
    assert len(r)==3 and r[0]in('R','I','Q') and all(type(k)is int and 0<=k<j for k in r[1:])
    if not ready:todo.append((j,True));todo.extend((k,False)for k in r[1:]if k not in memo)
    else:memo[j]=node(r[0],memo[r[1]],memo[r[2]])
   return memo[root]
  return get
 xi,ci,pi,c2i,c3i=map(reader,[X,C1,PART,C2,C3])
 N=lambda x:node('NUM',x);F=N(1);I=lambda a,b:node('I',a,b);Q=lambda v,a:node('Q',N(v),a);R=lambda x,y:node('R',N(x),N(y))
 Neg=lambda a:I(a,F);And=lambda a,b:Neg(I(a,Neg(b)));Ex=lambda v,a:Neg(Q(v,Neg(a)))
 def imp(j):assert terms[j][0]=='I';return terms[j][1:]
 def both(j):
  a,f=imp(j);assert f==F;a,b=imp(a);b,f=imp(b);assert f==F;return a,b
 def ex(j,v):
  a,f=imp(j);assert f==F and terms[a][0]=='Q' and terms[terms[a][1]]==('NUM',v)
  b,f=imp(terms[a][2]);assert f==F;return b
 def ands(xs):
  result=xs[-1]
  for x in reversed(xs[:-1]):result=And(x,result)
  return result
 def chain(j,n):
  xs=[]
  for _ in range(n-1):a,j=both(j);xs.append(a)
  return xs+[j]
 def closure(j,rows):
  for v,ids in rows:
   assert terms[j][0]=='Q' and terms[terms[j][1]]==('NUM',v);j=terms[j][2]
   for raw in ids:a,j=imp(j);assert a==xi(raw),(v,raw)
  return j
 W1=xi(9426);W3=xi(14002);H=xi(284);CL=xi(179);target1=xi(9457);target2=xi(13472);target3=xi(14018);O=xi(14031);Z=xi(16525);J=xi(16518)
 assert X['roots']=={'Class_X17':179,'EmptyClass_X17':284,'UDomain_X17':4055,'X0Composition_X17':9457,'X0Constant_X17':13472,'X0Inverse_X17':14018,'X0_X17':14027,'EmptyClassImpliesX0_X17':14031,'AllCurrentRelationsEmptyClassImpliesX0':16525}
 c1rows=[(19,[8]),(20,[13,503,3017,5077,5097]),(21,[18]),(22,[24,717,4005,6102,6107]),(23,[29]),(24,[34,851,5042,7112]),(25,[375]),(26,[380,1134,6069,8117])]
 c3rows=[(19,[8]),(20,[13,503,3017,5077,5097]),(21,[18]),(22,[24,717,4005,6102])]
 assert closure(target1,c1rows)==I(xi(8320),W1) and closure(target3,c3rows)==I(xi(13761),W3)
 assert closure(Z,[(19,[8]),(20,[13,503,3017,5077])])==J
 F1,F2=xi(8258),xi(8317);assert xi(8320)==And(F1,F2)
 assert PART['output']==2670 and len(PART['proof'])==23
 partial_pre,partial_out=imp(pi(PART['output']));assert partial_pre==And(H,F1)
 d1,b1=both(ex(partial_out,27));d2,b2=both(ex(b1,28));partial_fields=[d1,d2]+chain(b2,5)
 assert partial_fields==[xi(589),xi(594),xi(2210),ci(7415),ci(18676),xi(9385),xi(9402)]
 assert C2['output']==6843 and len(C2['proof'])==124 and c2i(C2['output'])==I(H,target2)
 markers={i:r['rule']for i,r in enumerate(C2['proof'])if r['rule'].startswith('IMPORT')}
 assert markers=={3:'IMPORT_REPLAYED_P',4:'IMPORT_REPLAYED_U',67:'IMPORT_REPLAYED_WITNESS'}
 assert {k:C2['parent_pins'][k]for k in ['P','U','WITNESS']}=={'P':'e6fe1ab797285e1019c49ab4f581d12ee6e4df23534232e02f88f17b3208d19d','U':'2b7f0c3c760222d6590cca99f8284b8f69859f609d588a74e342407a16c094bf','WITNESS':'83f204507cddef975bdc29966c4c77776fbd7f82186f61e460a1d753c1249097'}
 export='c3_emptySourceHasTypedUInverseWitnessFixed';assert C3['roots']==[export]
 rt=next(t for t in C3['templates']if t['name']==export);assert rt['output']==43815 and not rt['parameters'] and not rt['guards']
 assert len(rt['disequalities'])==253
 for a,b in rt['disequalities']:
  ra,rb=C3['terms'][a],C3['terms'][b];assert ra[0]==rb[0]=='NUM' and type(ra[1])is int and type(rb[1])is int and ra[1]>=0 and rb[1]>=0 and ra[1]!=rb[1]
 inverse_pre,inverse_out=imp(c3i(rt['output']));oldH,oldBij=both(inverse_pre)
 assert [inverse_pre,oldH,oldBij]==[c3i(i)for i in [33631,30834,33628]]
 od,inner=both(ex(inverse_out,23));B0=ex(inner,24);typed,extra=both(B0);td=chain(typed,7);ot=chain(extra,2)
 assert [od]+td+ot==[c3i(i)for i in [6544,6548,6563,7415,18676,28953,30152,7464,40485,41381]]
 B1=ands(td[:4]+ot);projected=Ex(23,And(od,Ex(24,B1)))
 assert O==I(And(CL,H),And(CL,And(target1,And(target2,target3))))
 # Reuse our corrected independent binding algorithm, not producer canonicalizer.
 enginepath=W/'lanes/integration/q-old-output-gamma01-independent-review/whole-binding-review/review_v2.py'
 assert sha(enginepath)=='b6060acb13fa55defc865b9b9b53d5f9814e004da31f9a77c4fb6a8e221cb369'
 old15=load('lanes/integration/q-old-output-gamma01-independent-review/whole-binding-review/receipt-v2.json','c14c5c77b94ac21152935190437418a66877e31f3a7cdeb0f0d1a375254aa412')
 assert old15['status']=='INDEPENDENT_WHOLE_SOURCE_BINDING_PASS' and len(old15['comparisons'])==15 and all(x['canonical_equal']for x in old15['comparisons'])
 original=next(z for z in ast.parse(enginepath.read_text()).body if isinstance(z,ast.FunctionDef)and z.name=='run');take=[];active=False
 for st in original.body:
  if isinstance(st,ast.Assign)and any(isinstance(x,ast.Name)and x.id=='fvs'for x in st.targets):active=True
  if active and isinstance(st,ast.FunctionDef)and st.name=='check':break
  if active:take.append(st)
 original.name='binding_engine';original.body=take+[ast.Return(ast.Call(ast.Name('locals',ast.Load()),[],[]))]
 env={'terms':terms,'budget':budget,'json':json,'hashlib':hashlib};exec(compile(ast.fix_missing_locations(ast.Module(body=[original],type_ignores=[])),str(enginepath),'exec'),env)
 engine=env['binding_engine']();canon=engine['canon'];fv=engine['source_fv']
 required_pairs=[('C1_whole_witness',partial_out,W1),('C3_emptyclass',H,oldH),('C3_bijection_input',xi(13761),oldBij),('C3_projected_whole_witness',projected,W3),('closed_active_depth',Q(17,O),Q(19,J))]
 pair_results=[]
 for name,a,b in required_pairs:
  assert canon(a)==canon(b),name;pair_results.append({'name':name,'free_labels':sorted(fv(a)),'canonical_root':canon(a)})
 assert fv(H)=={1,17} and fv(J)=={1,19}
 assert all(v not in fv(H)for v in range(19,27)) and 20 not in fv(J)
 assert canon(inverse_out)!=canon(W3) and canon(O)!=canon(Z)
 # Confirm the only inherited alias is a numeric identity, not an alpha rule.
 aliases=[];np={};ni={}
 def nm(row):
  if row not in ni:ni[row]=len(np);np[ni[row]]=row
  return ni[row]
 @lru_cache(None)
 def norm(j):
  r=C3['terms'][j]
  if r[0]in ('NUM','VAR'):return nm(tuple(r))
  a,b=norm(r[1]),norm(r[2])
  if r[0]=='R' and np[a]==('NUM',0)and np[b]==('NUM',0):return nm(('NUM',1))
  return nm((r[0],a,b))
 for tem in C3['templates']:
  for k,row in enumerate(tem['proof']):
   if row['rule']=='CODE_ALIAS_R00':
    assert row['args']==[k-1] and norm(row['formula'])==norm(tem['proof'][k-1]['formula']);aliases.append([tem['name'],k,k-1])
 assert aliases==[['c3_nativeIrreflexivityPositiveLabel',52,51]]
 # Actual guard-free interfaces, decoded by parameter position from native97.
 SI=lambda a,b:('I',a,b);SQ=lambda v,a:('Q',v,a);a,b,c='p0','p1','p2'
 schemata={'k':SI(a,SI(b,a)),'peirce':SI(SI(SI(a,b),a),a),'step11':SI(SI(SI(SI(a,b),c),b),SI(a,b)),'nativeS':SI(SI(a,SI(b,c)),SI(SI(a,b),SI(a,c))),'composition':SI(SI(a,b),SI(SI(b,c),SI(a,c))),'distribution':SI(SQ(c,SI(a,b)),SI(SQ(c,a),SQ(c,b)))}
 T,AA,Aap,BB,Bbp=['p'+str(i)for i in range(5)]
 schemata['conditionalImplicationForward']=SI(SI(T,SI(Aap,AA)),SI(SI(T,SI(BB,Bbp)),SI(T,SI(SI(AA,BB),SI(Aap,Bbp)))))
 for name,want in schemata.items():
  item=next(z for z in L['templates']if z['name']==name);pm={j:'p'+str(i)for i,j in enumerate(item['parameters'])}
  @lru_cache(None)
  def dec(j):
   if j in pm:return pm[j]
   r=L['terms'][j]
   if r[0]=='NUM':return r[1]
   return(r[0],dec(r[1]),dec(r[2]))
  assert dec(item['output'])==want and not item['guards']and not item['disequalities'],name
 # Independently derive all propositional helpers from K/S/Peirce/step11/H1.
 SF=('F',);SN=lambda A:SI(A,SF);SA=lambda A,B:SN(SI(A,SN(B)));SE=lambda v,A:SN(SQ(v,SN(A)))
 hs=[]
 def leaf(op,formula,assumptions=frozenset(),deps=()):hs.append((op,formula,assumptions,deps));assert len(hs)<50000;return len(hs)-1
 def fix(name,*args):
  def sub(t):
   if type(t)is str and t.startswith('p'):return args[int(t[1:])]
   if type(t)is tuple:return tuple(sub(z)for z in t)
   return t
  return leaf(name,sub(schemata[name]))
 def hmp(p,q):
  fm=hs[p][1];assert fm[0]=='I'and fm[1]==hs[q][1]
  return leaf('MP',fm[2],hs[p][2]|hs[q][2],(p,q))
 def assumption(A):j=len(hs);return leaf('temporary',A,frozenset({j}))
 def ident(A):return hmp(fix('step11',A,A,A),fix('peirce',A,A))
 @lru_cache(None)
 def discharge(h,r):
  op,B,uses,deps=hs[r];A=hs[h][1]
  if r==h:return ident(A)
  if h not in uses:return hmp(fix('k',B,A),r)
  assert op=='MP','no open generalization'
  p,q=deps;return hmp(hmp(fix('nativeS',A,hs[q][1],B),discharge(h,p)),discharge(h,q))
 def discharge_all(ids,r):
  for h in reversed(ids):r=discharge(h,r)
  return r
 def explode(f,A):
  assert hs[f][1]==SF
  ax=leaf('H1_0',SI(SE(0,SQ(0,A)),A))
  return hmp(ax,hmp(fix('k',SF,SQ(0,SN(SQ(0,A)))),f))
 def dne(nn):
  A=hs[nn][1][1][1];assert hs[nn][1]==SN(SN(A));n=assumption(SN(A))
  return hmp(fix('peirce',A,SF),discharge(n,explode(hmp(nn,n),A)))
 def intro(p,q):
  A,B=hs[p][1],hs[q][1];h=assumption(SI(A,SN(B)));return discharge(h,hmp(hmp(h,p),q))
 A=('atom','A');B=('atom','B');D=('atom','C');helpers={}
 pa,pb=assumption(A),assumption(B);helpers['AndIntro']=discharge_all([pa,pb],intro(pa,pb))
 p=assumption(SA(A,B));na=assumption(SN(A));aa=assumption(A)
 notB=explode(hmp(na,aa),SN(B));bad=discharge(aa,notB);nnA=discharge(na,hmp(p,bad));helpers['AndLeft']=discharge(p,dne(nnA))
 p=assumption(SA(A,B));nb=assumption(SN(B));nnB=discharge(nb,hmp(p,hmp(fix('k',SN(B),A),nb)));helpers['AndRight']=discharge(p,dne(nnB))
 p=assumption(SI(SA(A,B),D));pa,pb=assumption(A),assumption(B);helpers['Curry']=discharge_all([p,pa,pb],hmp(p,intro(pa,pb)))
 p=assumption(SI(A,B));nb,pa=assumption(SN(B)),assumption(A);helpers['Contra']=discharge_all([p,nb,pa],hmp(nb,hmp(p,pa)))
 ends={'AndIntro':SI(A,SI(B,SA(A,B))),'AndLeft':SI(SA(A,B),A),'AndRight':SI(SA(A,B),B),'Curry':SI(SI(SA(A,B),D),SI(A,SI(B,D))),'Contra':SI(SI(A,B),SI(SN(B),SN(A)))}
 helper_reach=set();todo=list(helpers.values())
 for name,r in helpers.items():assert hs[r][1]==ends[name]and not hs[r][2]
 while todo:
  j=todo.pop()
  if j in helper_reach:continue
  helper_reach.add(j);op,formula,assumps,deps=hs[j];assert not assumps and op!='temporary';todo.extend(deps)
 # Independent reconstruction of the displayed packet-function composition.
 rows=[]
 def emit(op,f,deps=(),args=()):
  assert all(type(j)is int and 0<=j<len(rows)for j in deps)
  rows.append({'op':op,'formula':f,'deps':list(deps),'args':list(args)});return len(rows)-1
 def pf(p):return rows[p]['formula']
 def fid(A):return emit('Id',I(A,A),args=[('formula',A)])
 def comp(p,q):a,b=imp(pf(p));bb,c=imp(pf(q));assert b==bb;return emit('Comp',I(a,c),(p,q))
 def kfix(A,G):return emit('Fix:k',I(A,I(G,A)),args=[('formula',A),('formula',G)])
 def mp(p,q):a,b=imp(pf(p));assert a==pf(q);return emit('MPpack',b,(p,q))
 def gen(v,p):assert type(v)is int and v>=0;return emit('GENpack',Q(v,pf(p)),(p,),[('label',v)])
 def qmap(v,p):
  A,B=imp(pf(p));d=emit('Fix:distribution',I(Q(v,I(A,B)),I(Q(v,A),Q(v,B))),args=[('formula',A),('formula',B),('label',v)])
  return mp(d,gen(v,p))
 def compare(A,B):assert canon(A)==canon(B);return emit('CompareR',I(A,B),args=[('formula',A),('formula',B)])
 def vac(A,v):assert v>0 and v not in fv(A);return emit('VacP',I(A,Q(v,A)),args=[('formula',A),('label',v)])
 def contra(p):A,B=imp(pf(p));return emit('Derived:Contra',I(Neg(B),Neg(A)),(p,))
 def exmap(v,p):return contra(qmap(v,contra(p)))
 def left(A,B):return emit('Derived:AndLeft',I(And(A,B),A),args=[('formula',A),('formula',B)])
 def right(A,B):return emit('Derived:AndRight',I(And(A,B),B),args=[('formula',A),('formula',B)])
 def join(p,q):H,A=imp(pf(p));HH,B=imp(pf(q));assert H==HH;return emit('Derived:JoinUnder',I(H,And(A,B)),(p,q))
 def amap(p,q):A,Ap=imp(pf(p));B,Bp=imp(pf(q));return emit('Derived:AndMap',I(And(A,B),And(Ap,Bp)),(p,q))
 def curry(p):AB,C=imp(pf(p));A,B=both(AB);return emit('Derived:Curry',I(A,I(B,C)),(p,))
 def imap(p,q):Ap,A=imp(pf(p));B,Bp=imp(pf(q));return emit('ImpMap',I(I(A,B),I(Ap,Bp)),(p,q))
 def select(A,path):
  p=fid(A);cur=A
  for side in path:
   assert side in(0,1);a,b=both(cur);p=comp(p,left(a,b)if side==0 else right(a,b));cur=[a,b][side]
  return p
 def addguards(H,p,guards):
  for G in reversed(guards):h,A=imp(pf(p));assert h==H;p=comp(p,kfix(A,G))
  return p
 def close(H,p,wrappers):
  for v,ids in reversed(wrappers):p=addguards(H,p,[xi(i)for i in ids]);p=comp(vac(H,v),qmap(v,p))
  return p
 pi1=emit('Supplier:C1_partial',I(partial_pre,partial_out));pi2=emit('Supplier:C2_complete',I(H,target2));pi3=emit('Supplier:C3_inverse',I(inverse_pre,inverse_out))
 base1=comp(curry(comp(pi1,compare(partial_out,W1))),imap(left(F1,F2),fid(W1)));assert pf(base1)==I(H,I(And(F1,F2),W1))
 pC1=close(H,base1,c1rows);assert pf(pC1)==I(H,target1)
 input3=amap(compare(H,oldH),compare(xi(13761),oldBij))
 paths=[[0,0],[0,1,0],[0,1,1,0],[0,1,1,1,0],[1,0],[1,1]]
 selected=[select(B0,path)for path in paths];selected_values=[imp(pf(x))[1]for x in selected];assert selected_values==td[:4]+ot
 projection_inner=selected[-1]
 for q in reversed(selected[:-1]):projection_inner=join(q,projection_inner)
 projection=exmap(23,amap(fid(od),exmap(24,projection_inner)));assert pf(projection)==I(inverse_out,projected)
 base3=curry(comp(comp(comp(input3,pi3),projection),compare(projected,W3)));assert pf(base3)==I(H,I(xi(13761),W3))
 pC3=close(H,base3,c3rows);assert pf(pC3)==I(H,target3)
 cl=left(CL,H);ec=right(CL,H);pOpen=join(cl,join(comp(ec,pC1),join(comp(ec,pi2),comp(ec,pC3))));assert pf(pOpen)==O
 go=gen(17,pOpen);gj=mp(compare(Q(17,O),Q(19,J)),go)
 point=addguards(J,fid(J),[xi(i)for i in [13,503,3017,5077]])
 l20=comp(vac(J,20),qmap(20,point));_,Qbody=imp(pf(l20));l19=comp(l20,kfix(Qbody,xi(8)));pClosed=mp(qmap(19,l19),gj);assert pf(pClosed)==Z
 roots={'EC_to_C1':pC1,'EC_to_C3':pC3,'open14031':pOpen,'closed16525':pClosed};assert roots==program['roots']=={'EC_to_C1':93,'EC_to_C3':202,'open14031':210,'closed16525':233}
 @lru_cache(None)
 def digest(j):
  r=terms[j];rep=r if r[0]=='NUM'else(r[0],digest(r[1]),digest(r[2]));return hashlib.sha256(repr(rep).encode()).hexdigest()
 def check_saved(prog):
  assert len(prog['rows'])==len(rows)==234 and prog['roots']==roots
  annotations={};reverse={}
  for index,(saved,want)in enumerate(zip(prog['rows'],rows)):
   assert set(saved)=={'op','deps','args','formula_syntax_sha256'}
   assert saved['op']==want['op'] and saved['deps']==want['deps'] and saved['formula_syntax_sha256']==digest(want['formula']),index
   assert len(saved['args'])==len(want['args'])
   for value,(kind,expected)in zip(saved['args'],want['args']):
    assert type(value)is int and value>=0
    if kind=='label':assert value==expected
    else:
     assert annotations.get(value,expected)==expected and reverse.get(expected,value)==value
     annotations[value]=expected;reverse[expected]=value
  seen=set();todo=list(roots.values())
  while todo:
   j=todo.pop()
   if j in seen:continue
   seen.add(j);todo.extend(prog['rows'][j]['deps'])
  assert seen==set(range(234)) and {pi1,pi2,pi3}<=seen
  return len(annotations)
 argmapcount=check_saved(program)
 actualrows=len(rows);negatives=[]
 def reject(name,fn):
  budget()
  try:fn()
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negatives.append(name)
  else:raise AssertionError('corruption accepted '+name)
 def bad(name,edit):z=copy.deepcopy(program);edit(z);reject(name,lambda:check_saved(z))
 bad('unproved supplier substituted',lambda z:z['rows'][pi3].__setitem__('op','ASSUME:C3'))
 bad('C2 supplier omitted',lambda z:z['rows'][206].__setitem__('deps',[ec,pC1]))
 bad('source equality used as a bare axiom',lambda z:z['rows'][3].__setitem__('op','ALPHA_CAST'))
 bad('open hypothesis introduced before GEN',lambda z:z['rows'][211].__setitem__('op','GEN_FROM_HYP'))
 bad('wrong GEN label',lambda z:z['rows'][211]['args'].__setitem__(0,19))
 bad('wrong final MP premise',lambda z:z['rows'][233]['deps'].__setitem__(1,211))
 bad('changed literal final formula',lambda z:z['rows'][233].__setitem__('formula_syntax_sha256',digest(O)))
 bad('ImpMap antecedent supplier exchanged',lambda z:z['rows'][8]['deps'].__setitem__(0,7))
 bad('stored formula argument reference changed',lambda z:z['rows'][7]['args'].__setitem__(0,z['rows'][6]['args'][0]))
 reject('Vac captures free17',lambda:vac(H,17))
 reject('raw C3 output skips projection',lambda:compare(inverse_out,W3))
 reject('open conclusion skips current-domain guards',lambda:compare(O,Z))
 reject('projection uses nonexistent conjunct path',lambda:select(B0,[0]*20))
 reject('wrong MP antecedent',lambda:mp(pi1,pi2))
 def unequal(a,b):assert a!=b
 assert I(H,I(F1,W1))!=pf(base1)
 reject('second Fun premise dropped',lambda:(_ for _ in()).throw(AssertionError())if pf(base1)!=I(H,I(F1,W1))else None)
 assert all(not hs[r][2]for r in helpers.values())
 budget();assert len(engine['contexts'])<50000 and len(terms)<50000 and len(hs)<50000
 report.update(status='INDEPENDENT_CONVENTIONAL_ENCLOSING_CONSUMER_SOURCE_PASS',review_revision={'prior_reviewer_sha256':sha(HERE/'review.py'),'prior_receipt_sha256':sha(HERE/'receipt.json'),'prior_success_seconds':0.6335860999533907,'changes':'Explicitly check natural-number root guard values; correct one dependency-control label; add a direct stored formula-reference corruption. Source, mathematical proof, and all conclusions unchanged.'},targets={'C1':[284,9457],'C3':[284,14018],'open':14031,'closed':16525},exact_binding_pairs=pair_results,binding_contexts=len(engine['contexts']),prior_all15_binding_receipt_sha256=inputs['lanes/integration/q-old-output-gamma01-independent-review/whole-binding-review/receipt-v2.json']['sha256'],binding_checker_sha256=sha(enginepath),canonical_c1_wrappers=c1rows,canonical_c3_wrappers=c3rows,final_current_domain_wrappers=[(19,[8]),(20,[13,503,3017,5077])],emptyclass_free_labels=sorted(fv(H)),closed_body_free_labels=sorted(fv(J)),c3_retained_fields=[6544,6548,6563,7415,18676,40485,41381],c3_projected_away_fields=[28953,30152,7464],c3_literal_root_guards_checked=253,c3_numeric_aliases=aliases,c2_resolved_marker_rows=markers,closed_helper_endpoints=list(helpers),helper_source_nodes=len(hs),reachable_closed_helper_nodes=len(helper_reach),actual_program_rows=actualrows,all_program_rows_consumed=True,all_three_suppliers_consumed=True,formula_argument_annotation_bindings=argmapcount,program_check='Exact op/dependency/formula fingerprints reconstructed from source and proof text. Nonoperative producer-pool formula-ID annotations checked by a consistent one-to-one correspondence; their numeric storage IDs are not mathematical formula codes.',negative_controls=negatives,source_pool_nodes=len(terms),native_replays=0,numeric_packets_expanded=0,elapsed_seconds=time.monotonic()-START,scope='Conventional PRA packet-producing consumer proof and exact source/program interfaces, using the named separately reviewed CompareR, VacP, append/packing and actual prior finite supplier derivations as proof dependencies. No new axiom or success premise, no fresh native supplier replay, no numerical packet evaluation, no ordinary-Q/machine/kernel claim.',independence='No producer source/checker imports. Own raw source reconstruction and own helper derivations; only own corrected binding engine reused. Producer JSON program is compared to the independently reconstructed composition; supplier replay receipts are provenance, never program rows or proof premises.')
try:run()
except Exception as e:report.update(status='INDEPENDENT_CONVENTIONAL_CONSUMER_REVIEW_FAILED',error=repr(e),traceback=traceback.format_exc(limit=10),elapsed_seconds=time.monotonic()-START)
report['inputs']=inputs;raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576;OUT.open('xb').write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in ('inputs','canonical_c1_wrappers','canonical_c3_wrappers')},indent=2))
