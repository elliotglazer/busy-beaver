"""Independent bounded symbolic replay of the exact R00 code-alias overlay."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json
H=Path(__file__).resolve().parent; ROOT=H.parents[2]; M=ROOT/'lanes/logical-basis/bb195-metatheory'
pins={
'native-irreflexivity-r00-erasure.txt':'ce35433d79b67917074c74e54bf5b845beec5c0b70475dd54496e53af6200d84',
'native-irreflexivity-r00-certificate.json':'e7734b521018f47b251b4105a8fccee2b9b741491b50c65997b509781237beb3',
'build-native-irreflexivity-r00.py':'05b73c9977179d581374a657927dea0331f66767696972200815d6fb57b9cdd4',
'check-native-irreflexivity-r00.py':'bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89',
'native-r-only-library-q218.json':'3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'}
for f,h in pins.items():assert hashlib.sha256((M/f).read_bytes()).hexdigest()==h
C=json.loads((M/'native-irreflexivity-r00-certificate.json').read_text()); B=json.loads((M/'native-r-only-library-q218.json').read_text())
reader=H/'review_native_implication_transport.py'
assert hashlib.sha256(reader.read_bytes()).hexdigest()=='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
mod=ast.parse(reader.read_text()); defs=[n for n in mod.body if isinstance(n,ast.FunctionDef) and n.name!='check']
core=copy.deepcopy(next(n for n in mod.body if isinstance(n,ast.FunctionDef) and n.name=='check'))
end=next(i for i,n in enumerate(core.body) if isinstance(n,ast.Assert) and "cert['roots']" in ast.unparse(n.test))
core.name='replay';core.body=core.body[1:end]+ast.parse('return proved,sizes,maxdepth,counts').body
class Gate(ast.NodeTransformer):
 def visit_Constant(self,n):return ast.copy_location(ast.Constant('GATE_Q218'),n) if n.value=='GATE' else n
core=Gate().visit(core)
# New normal forms are computed bottom-up on the already validated acyclic pool.
pos=next(i for i,n in enumerate(core.body) if isinstance(n,ast.FunctionDef) and n.name=='build')
core.body[pos:pos]=ast.parse("""
normal=[]
for t in terms:
    if t[0] in ('NUM','VAR'): n=tuple(t)
    else:
        left,right=normal[t[1]],normal[t[2]]
        n=('NUM',1) if t[0]=='R' and left==('NUM',0) and right==('NUM',0) else (t[0],left,right)
    normal.append(n)
""").body
alias=ast.parse("""
if kind=='CODE_ALIAS_R00':
    assert len(args)==1 and type(args[0]) is int and 0<=args[0]<j
    previous=args[0]
    assert normal[rows[previous]]==normal[row['formula']]
    result=row['formula']; size=rs[previous]; depth=rd[previous]
""").body[0]
class AddAlias(ast.NodeTransformer):
 def visit_If(self,n):
  n=self.generic_visit(n)
  if ast.unparse(n.test)=="kind == 'CALL'":
   out=copy.deepcopy(alias);out.orelse=[n];return out
  return n
core=AddAlias().visit(core)
ns={'lru_cache':lru_cache,'Counter':Counter};exec(compile(ast.fix_missing_locations(ast.Module(body=defs+[core],type_ignores=[])),str(reader)+'+independent-alias','exec'),ns)
oldgate=ns['expected_gate']
def gate(a,b,c):
 old=oldgate(a,b,c);ev=old[1][1];mv=old[1][2][1];ca=old[1][2][2][1]
 return ['I',['I',ca,['I',ev,['I',mv,'F']]],'F']
ns['expected_gate']=gate
# Compare the author's transformed old branches as AST, without running its writes.
am=ast.parse((M/'check-native-irreflexivity-r00.py').read_text()); prefix=[]
for stmt in am.body:
 if isinstance(stmt,ast.Assign) and isinstance(stmt.targets[0],ast.Name) and stmt.targets[0].id=='p':break
 prefix.append(stmt)
env={'__file__':str(M/'check-native-irreflexivity-r00.py')};exec(compile(ast.Module(body=prefix,type_ignores=[]),'author-overlay-prefix','exec'),env)
author=copy.deepcopy(env['core']);old=copy.deepcopy(env['env']['core'])
author.name=old.name;author.body=[n for n in author.body if not(isinstance(n,ast.FunctionDef) and n.name=='norm_r00')]
class Strip(ast.NodeTransformer):
 def visit_If(self,n):
  if ast.unparse(n.test)=="kind == 'CODE_ALIAS_R00'":assert len(n.orelse)==1;return self.visit(n.orelse[0])
  return self.generic_visit(n)
author=Strip().visit(author)
assert ast.dump(author,include_attributes=False)==ast.dump(old,include_attributes=False)

def check(c,prefix=True):
 assert c['source_pin']==B['source_pin'] and c['parent_certificate_sha256']==pins['native-r-only-library-q218.json']
 assert c['format']=='native-irreflexivity-exact-r00-alias-v1'
 if prefix:assert c['templates'][:95]==B['templates'] and c['terms'][:len(B['terms'])]==B['terms']
 done,sizes,depths,counts=ns['replay'](c)
 assert len(done)==98
 names=['nativeZeroIrreflexivityCodeIdentity','nativeIrreflexivityPositiveLabel','nativeUniversalIrreflexivityPositiveLabel']
 assert c['roots']==names
 pool={tuple(t):i for i,t in enumerate(c['terms'])}; z=pool[('NUM',0)];f=pool[('NUM',1)]
 build=lambda k,a,b:pool[(k,a,b)]
 a=done[names[1]]['parameters'][0]
 forms=[build('I',build('R',z,z),f),build('I',build('R',a,a),f),build('Q',a,build('I',build('R',a,a),f))]
 for i,name in enumerate(names):
  s=done[name]
  assert s['parameters']==([] if i==0 else [a]) and s['guards']==[]
  assert s['disequalities']==([] if i==0 else [[a,z]])
  assert s['output']==forms[i] and len(s['proof'])==[4,60,61][i]
  assert sizes[name]==[49,2242322,2242323][i]
 assert counts['CODE_ALIAS_R00']==3
 return done,sizes,depths,counts
D,S,DP,CT=check(C)
# Small direct numeric samples are diagnostics, not the proof of universal identity.
maxbits=0;numeric=0
for av in (0,1,2,7,17):
 @lru_cache(None)
 def val(i):
  global maxbits
  t=C['terms'][i]
  if t[0]=='NUM':return t[1]
  if t[0]=='VAR':assert t[1]=='nativeIRR';return av
  a,b=val(t[1]),val(t[2]);assert 2*max(a.bit_length(),b.bit_length())+8<=4096
  if t[0]=='Q':a,b=b,a
  out=2*(a+b)*(a+b+1)+4*b+{'I':0,'R':1,'Q':2,'E':3}[t[0]]
  maxbits=max(maxbits,out.bit_length());return out
 for s in C['templates'][95:]:
  for r in s['proof']:
   if r['rule']=='CODE_ALIAS_R00':assert val(s['proof'][r['args'][0]]['formula'])==val(r['formula']);numeric+=1
neg=[]
for mode in ['missing_guard','H3_order','H5_order','self_reference','future_reference','negative_reference','boolean_reference','wrong_falsity','nonzero_R_alias','I00_alias','unknown_semantic_cast','open_HYP','old_branch_changed']:
 c=copy.deepcopy(C);s=c['templates'][-2];r=next(r for r in s['proof'] if r['rule']=='CODE_ALIAS_R00');j=s['proof'].index(r)
 def term(t):
  try:return c['terms'].index(t)
  except ValueError:c['terms'].append(t);return len(c['terms'])-1
 z=term(['NUM',0]);f=term(['NUM',1])
 if mode=='missing_guard':s['disequalities']=[]
 elif mode=='H3_order':
  rr=next(t for t in s['proof'] if t['rule']=='H3');rr['args'][1:]=rr['args'][1:][::-1]
 elif mode=='H5_order':next(t for t in s['proof'] if t['rule']=='H5')['args'].reverse()
 elif mode in ['self_reference','future_reference','negative_reference','boolean_reference']:r['args']=[{'self_reference':j,'future_reference':j+1,'negative_reference':-1,'boolean_reference':True}[mode]]
 elif mode=='wrong_falsity':r['formula']=z
 elif mode in ['nonzero_R_alias','I00_alias']:
  s=c['templates'][95];r=next(t for t in s['proof'] if t['rule']=='CODE_ALIAS_R00')
  inner=term(['R',z,f]) if mode=='nonzero_R_alias' else term(['I',z,z]);r['formula']=term(['I',inner,f])
 elif mode=='unknown_semantic_cast':r['rule']='SEMANTIC_EQUIVALENCE'
 elif mode=='open_HYP':s['proof'][0]['rule']='HYP'
 else:c['templates'][0]['proof'][0]['formula']=z
 try:check(c,prefix=(mode=='old_branch_changed'))
 except (AssertionError,KeyError,IndexError,ValueError):neg.append(mode)
 else:raise AssertionError(('accepted invalid overlay',mode))
# Rule scope: arbitrary parameters remain opaque; no I00 or nonzero R simplification.
def norm(t):
 if t[0] in ('NUM','VAR'):return t
 a,b=norm(t[1]),norm(t[2]);return ('NUM',1) if t[0]=='R' and a==b==('NUM',0) else (t[0],a,b)
f=('NUM',1);z=('NUM',0);a=('VAR','opaque','a')
assert norm(('R',z,z))==f
assert norm(('I',('R',z,z),a))==('I',f,a)
assert norm(('R',a,a))!=f and norm(('I',z,z))!=z and norm(('R',z,f))!=f
result={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_EXACT_R00_ERASURE_AND_IRR_PASS','pins':pins,'templates':len(D),'old_templates_literal_prefix':95,'old_checker_branches_AST_identical':True,'alias_rows':CT['CODE_ALIAS_R00'],'roots':{n:{'tree_nodes_after_erasure':S[n],'depth':DP[n]} for n in C['roots']},'negative_controls':neg,'numeric_alias_diagnostics':numeric,'maximum_diagnostic_bits':maxbits,'scope':'Exact natural-code alias, finite native symbolic replay and conventional zero-row erasure. No updated numeric emitter, kernel theorem, AS graph facts or literal machine claim.'}
out=H/'native-r00-erasure-independent-check.json';assert not out.exists();out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
