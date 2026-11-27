"""Exact R00 numeric alias overlay. All old native checks stay unchanged."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,copy,json,hashlib
H=Path(__file__).resolve().parent
old=H/'check-native-library-q218.py'
assert hashlib.sha256(old.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
module=ast.parse(old.read_text());prefix=[]
for stmt in module.body:
 if isinstance(stmt,ast.Assign) and isinstance(stmt.targets[0],ast.Tuple):break
 prefix.append(stmt)
env={'__file__':str(old)};exec(compile(ast.Module(body=prefix,type_ignores=[]),str(old),'exec'),env)
core=copy.deepcopy(env['core']);core.name='replay_alias'
norm=ast.parse('''
@lru_cache(None)
def norm_r00(i):
    t=terms[i]
    if t[0] in ('NUM','VAR'):return tuple(t)
    a,b=norm_r00(t[1]),norm_r00(t[2])
    if t[0]=='R' and a==b==('NUM',0):return ('NUM',1)
    return (t[0],a,b)
''').body[0]
core.body.insert(1,norm)
branch=ast.parse('''
if kind=='CODE_ALIAS_R00':
    assert len(args)==1 and type(args[0]) is int and 0<=args[0]<j
    prior=args[0]
    assert norm_r00(rows[prior])==norm_r00(row['formula'])
    result=row['formula'];size=rs[prior];depth=rd[prior]
''').body[0]
class AliasOverlay(ast.NodeTransformer):
 def visit_If(self,node):
  node=self.generic_visit(node)
  if ast.unparse(node.test)=="kind == 'CALL'":
   replacement=copy.deepcopy(branch);replacement.orelse=[node];return replacement
  return node
core=AliasOverlay().visit(core)
ns=dict(env['ns']);exec(compile(ast.fix_missing_locations(ast.Module(body=[core],type_ignores=[])),str(old)+'+R00','exec'),ns)
p=H/'native-irreflexivity-r00-certificate.json';raw=p.read_bytes();c=json.loads(raw)
PIN='e7734b521018f47b251b4105a8fccee2b9b741491b50c65997b509781237beb3'
assert hashlib.sha256(raw).hexdigest()==PIN
parent=json.loads((H/'native-r-only-library-q218.json').read_text())
assert c['templates'][:95]==parent['templates'] and c['terms'][:len(parent['terms'])]==parent['terms']

def check(c):
 assert c['source_pin']==parent['source_pin']
 return ns['replay_alias'](c)
proved,sizes,depths,counts=check(c)
# Direct arithmetic check of each NEW alias only, with a pre-operation bit cap.
t=c['terms'];maxbits=0;numeric_checks=0
for a in (0,1,2,7,17):
 @lru_cache(None)
 def val(i):
  global maxbits
  x=t[i]
  if x[0]=='NUM':return x[1]
  if x[0]=='VAR':assert x[1]=='nativeIRR';return a
  p,q=val(x[1]),val(x[2]);assert 2*max(p.bit_length(),q.bit_length())+8<=4096
  if x[0]=='Q':p,q=q,p
  z=2*(p+q)*(p+q+1)+4*q+{'I':0,'Q':2,'R':1,'E':3}[x[0]]
  maxbits=max(maxbits,z.bit_length());return z
 for s in c['templates'][95:]:
  for r in s['proof']:
   if r['rule']=='CODE_ALIAS_R00':
    assert val(s['proof'][r['args'][0]]['formula'])==val(r['formula']);numeric_checks+=1
neg=[]
for mode in ['nonzero_diagonal_alias','wrong_false_code','missing_positive_guard','wrong_H3_order','wrong_H5_order','forward_alias']:
 d=copy.deepcopy(c);s=d['templates'][-2]
 if mode=='nonzero_diagonal_alias':
  z=d['templates'][-3];rr=next(r for r in z['proof'] if r['rule']=='CODE_ALIAS_R00')
  rid=d['terms'][rr['formula']][1];d['terms'][rid][2]=next(i for i,x in enumerate(d['terms']) if x==['NUM',1])
 elif mode=='wrong_false_code':
  rr=next(r for r in s['proof'] if r['rule']=='CODE_ALIAS_R00');rr['formula']=next(i for i,x in enumerate(d['terms']) if x==['NUM',0])
 elif mode=='missing_positive_guard':s['disequalities']=[]
 elif mode=='wrong_H3_order':
  rr=next(r for r in s['proof'] if r['rule']=='H3');rr['args'][1],rr['args'][2]=rr['args'][2],rr['args'][1]
 elif mode=='wrong_H5_order':
  rr=next(r for r in s['proof'] if r['rule']=='H5');rr['args'].reverse()
 else:
  j=next(i for i,r in enumerate(s['proof']) if r['rule']=='CODE_ALIAS_R00');s['proof'][j]['args']=[j]
 try:check(d)
 except (AssertionError,KeyError,IndexError,RecursionError):neg.append(mode)
 else:raise AssertionError(('bad alias/native proof accepted',mode))
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'EXACT_R00_ALIAS_OVERLAY_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW',
'certificate_sha256':PIN,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
'roots':{n:{'primitive_tree_nodes':sizes[n],'depth':depths[n]} for n in c['roots']},
'negative_controls':neg,'bounded_numeric_alias_checks':numeric_checks,'largest_numeric_alias_bits':maxbits,
'alias_primitive_cost':0,'scope':'Only exact numeric-code equality; no semantic casts or kernel theorem.'}
p=H/'native-irreflexivity-r00-check.json';assert not p.exists();p.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
