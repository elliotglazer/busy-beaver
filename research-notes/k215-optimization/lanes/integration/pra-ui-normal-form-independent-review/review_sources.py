from pathlib import Path
import argparse, copy, hashlib, json, time
ROOT=Path(__file__).resolve().parents[3]
HERE=Path(__file__).resolve().parent
BASE='lanes/integration/pra-proof-translation-technique-review/'
PINS={
 'ui':(BASE+'ui-normal-form-consumer/pra-ui-normal-form-consumer.txt','1fe7916d87c92177a4e0dc40ed0b00f24cae87efe55fd65586c5577fbadd2a41'),
 'comparison':(BASE+'ui-normal-form-consumer/pra-positive-alpha-comparison-corollary.txt','0b7515557ce5ee81f3efb24d60081881305e8410bf54736bd867c703a45c2e21'),
 'helper':(BASE+'pra-positive-vta-corollary.txt','d3792cfe61e1ff759078d713df5ba9e6b6dd327c1d3e4b9002304761d6f8fe9b'),
 'append':(BASE+'fixed-library-instantiation-append-lemma.txt','493e289904945ec4a99e45cdc6b18d8a8c3ee3496d8efa8d66374983ac65a36d'),
 'binding':('lanes/k-schema/viable-alternative/source-substitution-neighborhood-binding-proof.txt','42903c7300f6ab5f530f078d4d520233d92d3fdd9b96f219e55bc4af2e5fa9ff'),
 'old_ui':('lanes/k-schema/viable-alternative/uniform-universal-instantiation.txt','7ee8b7856e885ae8d6f8252f5a97a6d72e80a3a50b4fb2e12dc90faf7743a95c'),
 'budget':('lanes/k-schema/viable-alternative/uniform-ui-current-label-addendum.txt','fbb1b739fbd142dc60ed2f6532185545426216b3e13ec5d2f60626ab4a4446ae'),
 'packet':('lanes/logical-basis/bb195-metatheory/packed-native-proof-delta0.txt','efefdfc15af708b96571ddbfdeebd25156898b135125bd2efb17aae2f5180b98'),
 'transfer':('lanes/q-machine/viable-alternative/positive-native-compiler-q218-transfer.txt','6dabe785ea8103d2f1169386a6cd0ab399eaf4b0309c682ca6cad0de13f28932'),
 'base97':('lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'),
 'old94':('lanes/k-schema/viable-alternative/native-universal-instance-certificate.json','60c661f57b84b289be289f932c9fb5e048a7fbf60d1f2eb447767b028f569c03'),
}
EXTRAS=['universalSeriality','universalSelfInstanceFromVacuity']
class DAG:
 def __init__(self):self.rows=[];self.lookup={}
 def put(self,*row):
  if row not in self.lookup:self.lookup[row]=len(self.rows);self.rows.append(row)
  return self.lookup[row]
 def I(self,a,b):return self.put('I',a,b)
 def Q(self,x,a):return self.put('Q',x,a)
 def E(self,x,y):return self.put('E',x,y)
 def chain(self,*xs):
  out=xs[-1]
  for x in xs[-2::-1]:out=self.I(x,out)
  return out
 def ex(self,x,a):return self.I(self.Q(x,self.I(a,self.put('NUM',1))),self.put('NUM',1))
 def term(self,lib,index,env,cache):
  if index in env:return env[index]
  if index in cache:return cache[index]
  r=lib['terms'][index]
  assert r[0]!='VAR',('unscoped',index)
  if r[0]=='NUM':assert len(r)==2 and type(r[1]) is int and r[1]>=0;v=self.put(*r)
  else:
   assert r[0] in ['I','Q','E','R'] and len(r)==3
   assert all(type(k) is int and 0<=k<index for k in r[1:])
   v=self.put(r[0],*(self.term(lib,k,env,cache) for k in r[1:]))
  cache[index]=v;return v
 def inst(self,lib,s,values):
  assert len(s['parameters'])==len(set(s['parameters']))==len(values)
  assert all(lib['terms'][i][0]=='VAR' for i in s['parameters'])
  e=dict(zip(s['parameters'],values));m={}
  f=lambda x:self.term(lib,x,e,m)
  return f(s['output']),tuple(tuple(f(x) for x in p) for p in s['guards']),tuple(tuple(f(x) for x in p) for p in s.get('disequalities',[]))

def replay_added(base,old,extras):
 d=DAG();registry={t['name']:(base,t) for t in base['templates']};prior={t['name']:t for t in old['templates']};report=[];calls=set()
 assert [t['name'] for t in extras]==EXTRAS
 for s in extras:
  assert s['name'] not in registry and len(s['parameters'])==2
  assert not s['guards'] and not s.get('disequalities',[])
  vals=[d.put('PARAM',j) for j in range(2)];env=dict(zip(s['parameters'],vals));memo={}
  tr=lambda i:d.term(old,i,env,memo)
  rows=[];dependencies=[];row_report=[]
  for i,r in enumerate(s['proof']):
   rule=r['rule'];a=r['args'];out=tr(r['formula']);deps=[]
   if rule=='CALL':
    assert len(a)==3 and not a[2];name,params,_=a
    lb,ss=registry[name];ov=prior[name];pp=[d.put('COMPARE',j) for j in range(len(ss['parameters']))]
    assert d.inst(lb,ss,pp)==d.inst(old,ov,pp)
    expected,orders,diffs=d.inst(lb,ss,list(map(tr,params)))
    assert not orders and not diffs;calls.add(name)
   elif rule=='MP':
    assert len(a)==2 and all(type(k) is int and 0<=k<i for k in a)
    major,minor=a;assert rows[major]==d.I(rows[minor],out);expected=out;deps=a
   elif rule=='GEN':
    assert len(a)==2 and type(a[1]) is int and 0<=a[1]<i
    expected=d.Q(tr(a[0]),rows[a[1]]);deps=[a[1]]
   elif rule=='H1':
    assert len(a)==2;x,c=map(tr,a);expected=d.I(d.ex(x,d.Q(x,c)),c)
   elif rule=='H5':
    assert len(a)==2;x,y=map(tr,a);expected=d.ex(x,d.E(y,x))
   elif rule=='H6':
    assert len(a)==3;x,c,e=map(tr,a);expected=d.chain(d.Q(x,c),d.Q(x,d.I(c,e)),d.Q(x,e))
   else:raise AssertionError(('unexpected rule',rule))
   assert expected==out,(s['name'],i,rule)
   rows.append(out);dependencies.append(deps);row_report.append({'row':i,'rule':rule,'local_premises':deps,'called':a[0] if rule=='CALL' else None})
  end=s['endpoint'];assert type(end) is int and 0<=end<len(rows);assert rows[end]==tr(s['output'])
  x,c=vals
  required=d.I(d.Q(x,c),d.ex(x,c)) if s['name']==EXTRAS[0] else d.I(d.I(d.Q(x,c),d.Q(x,d.Q(x,c))),d.I(d.Q(x,c),c))
  assert rows[end]==required
  seen=set();todo=[end]
  while todo:
   q=todo.pop()
   if q not in seen:seen.add(q);todo.extend(dependencies[q])
  report.append({'name':s['name'],'rows':len(rows),'reachable':len(seen),'endpoint':end,'every_row_checked':True,'trace':row_report})
  registry[s['name']]=(old,s)
 return {'templates':report,'calls':sorted(calls),'symbolic_terms':len(d.rows)}

def public_interfaces(base):
 d=DAG();p=[d.put('P',j) for j in range(5)];a,b,c,e,f=p;I,Q=d.I,d.Q
 expect={
 'k':(2,d.chain(a,b,a)),
 'nativeS':(3,d.chain(I(a,I(b,c)),I(a,b),I(a,c))),
 'peirce':(2,I(I(I(a,b),a),a)),
 'step11':(3,I(I(I(I(a,b),c),b),I(a,b))),
 'composition':(3,d.chain(I(a,b),I(b,c),I(a,c))),
 'distribution':(3,I(Q(c,I(a,b)),I(Q(c,a),Q(c,b)))),
 'conditionalImplicationForward':(5,d.chain(I(a,I(c,b)),I(a,I(e,f)),a,I(I(b,e),I(c,f)))),
 'exchange':(3,I(I(a,I(b,c)),I(b,I(a,c)))),
 'nativeSpecializationQuantifiedInputs':(4,d.chain(Q(a,I(c,I(d.E(b,a),e))),Q(a,I(e,Q(a,e))),I(Q(a,c),e)))
 }
 registry={s['name']:s for s in base['templates']}
 for name,(n,conclusion) in expect.items():assert d.inst(base,registry[name],p[:n])==(conclusion,(),())
 C=p[0];pe=d.inst(base,registry['peirce'],[C,C])[0];step=d.inst(base,registry['step11'],[C,C,C])[0];assert step==I(pe,I(C,C))
 return list(expect)

F=('F',)
def valid(t):
 if t==F:return True
 if not isinstance(t,tuple):return False
 if len(t)==3 and t[0]=='R':return all(type(v) is int and v>0 for v in t[1:])
 if len(t)==3 and t[0]=='I':return valid(t[1]) and valid(t[2])
 return len(t)==3 and t[0]=='Q' and type(t[1]) is int and t[1]>0 and valid(t[2])
def labs(t):
 if t==F:return set()
 if t[0] in ('R','Eq'):return set(t[1:])
 if t[0]=='I':return labs(t[1])|labs(t[2])
 return {t[1]}|labs(t[2])
def free(t):
 if t==F:return set()
 if t[0] in ('R','Eq'):return set(t[1:])
 if t[0]=='I':return free(t[1])|free(t[2])
 return free(t[2])-{t[1]}
def subst(t,x,y):
 if x==y or x not in free(t):return t
 if t[0] in ('R','Eq'):return (t[0],*(y if n==x else n for n in t[1:]))
 if t[0]=='I':return ('I',subst(t[1],x,y),subst(t[2],x,y))
 z,a=t[1:]
 if z==x:return t
 if z==y:
  w=1+max(labs(a)|{x,y});a=subst(a,z,w);z=w
 return ('Q',z,subst(a,x,y))
def normal(t,h,k=0):
 assert all(x<h+k for x in labs(t))
 if t==F or t[0]=='R':return t
 if t[0]=='I':return ('I',normal(t[1],h,k),normal(t[2],h,k))
 z,a=t[1:];w=h+k;assert w not in labs(a)
 return ('Q',w,normal(subst(a,z,w),h,k+1))
def binding(t,stack=()):
 if t==F:return F
 if t[0] in ('R','Eq'):return (t[0],*(('bound',stack.index(n)) if n in stack else ('free',n) for n in t[1:]))
 if t[0]=='I':return ('I',binding(t[1],stack),binding(t[2],stack))
 return ('Q',binding(t[2],(t[1],)+stack))
def canonical_from_binding(t,h,stack=()):
 if t==F:return F
 if t[0]=='R':return ('R',*(stack[v[1]] if v[0]=='bound' else v[1] for v in t[1:]))
 if t[0]=='I':return ('I',canonical_from_binding(t[1],h,stack),canonical_from_binding(t[2],h,stack))
 w=h+len(stack);return ('Q',w,canonical_from_binding(t[1],h,(w,)+stack))
def expand(t,q):
 I=lambda a,b:('I',a,b);N=lambda a:I(a,F);And=lambda a,b:N(I(a,N(b)));Iff=lambda a,b:And(I(a,b),I(b,a))
 if t==F or t[0]=='R':return t
 if t[0]=='Eq':
  x,y=t[1:];return And(('Q',q,Iff(('R',x,q),('R',y,q))),('Q',q,Iff(('R',q,x),('R',q,y))))
 if t[0]=='I':return I(expand(t[1],q),expand(t[2],q))
 return ('Q',t[1],expand(t[2],q))
def syntax_checks():
 samples=[F,('R',1,2),('Eq',1,2),('Q',1,('Eq',1,2)),('Q',2,('Eq',1,2)),('Q',2,('Q',2,('Eq',1,2))),('Q',1,('Q',2,('R',1,2))),('I',('Q',2,('Eq',1,2)),('Q',2,('R',2,1)))]
 count=0
 for a in samples:
  for x,y in [(1,1),(1,2),(2,1),(1,3),(3,2)]:
   b=subst(a,x,y);q=1+max(labs(a)|labs(b)|{x,y});c=subst(expand(a,q),x,y);d=expand(b,q);h=1+max(labs(c)|labs(d)|{0})
   assert valid(c) and valid(d) and binding(c)==binding(d)
   n=normal(c,h);assert n==normal(d,h)==canonical_from_binding(binding(c),h)
   assert free(n)==free(c) and binding(n)==binding(c);count+=1
 bad=[('E',1,2),('R',0,1),('Q',0,('R',1,2)),0,('R',0,0)]
 assert all(not valid(t) for t in bad) and valid(F)
 a=('Q',1,('Q',2,('R',1,2)));b=('Q',1,('Q',2,('R',2,1)))
 assert free(a)==free(b) and binding(a)!=binding(b)
 a=('Q',2,('Eq',1,2));b=subst(a,1,2)
 assert 3 not in labs(a)|{1,2} and 3 in labs(b)
 assert binding(subst(expand(a,3),1,2))!=binding(expand(b,3))
 try:normal(('Q',1,('R',1,2)),2)
 except AssertionError:pass
 else:raise AssertionError('capture accepted')
 a=('R',1,2);assert 1 in free(a) and 1 not in free(('Q',1,a))
 return {'small_cases':count,'domain_rejections':len(bad),'controls':['same shape and FV but different binding','input-only probe freshness','capturing H','same-variable incorrect body-vacuity'],'method':'Examples corroborate the written universal proof; independent expected normal tree is rebuilt directly from de Bruijn incidence.'}

def main():
 start=time.monotonic();inputs={};data={}
 for key,(name,pin) in PINS.items():
  raw=(ROOT/name).read_bytes();sha=hashlib.sha256(raw).hexdigest();assert sha==pin,(key,sha);assert len(raw)<3*1024*1024
  inputs[key]={'path':name,'sha256':sha,'bytes':len(raw)}
  if key in ('base97','old94'):
   data[key]=json.loads(raw);assert len(data[key]['terms'])<50000
 for name in [BASE+'ui-normal-form-consumer/check_ui_consumer_sources_v3.py','lanes/logical-basis/bb195-metatheory/ordinary-q-flat-verifier.py']:
  raw=(ROOT/name).read_bytes();inputs[name]={'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'mode':'read as source only; no import or execution'}
 b,o=data['base97'],data['old94'];extras=o['templates'][-2:];r=replay_added(b,o,extras);interfaces=public_interfaces(b)
 negatives=[]
 def reject(name,fn):
  ex=copy.deepcopy(extras);fn(ex)
  try:replay_added(b,o,ex)
  except (AssertionError,IndexError,KeyError,ValueError):negatives.append(name)
  else:raise AssertionError('corruption accepted '+name)
 reject('wrong serial output',lambda e:e[0].__setitem__('output',e[0]['parameters'][1]))
 reject('self without explicit vacuity',lambda e:e[1].__setitem__('output',e[1]['parameters'][1]))
 reject('HYP insertion',lambda e:e[0]['proof'][0].__setitem__('rule','HYP'))
 reject('old gate insertion',lambda e:e[0]['proof'][0].__setitem__('rule','GATE'))
 reject('guard smuggling',lambda e:e[0]['guards'].append(e[0]['parameters']))
 reject('missing serial supplier',lambda e:e.pop(0))
 reject('parameter order reversal',lambda e:e[0]['parameters'].reverse())
 def forward(e):
  for i,r in enumerate(e[0]['proof']):
   if r['rule']=='GEN':r['args'][1]=i;return
 reject('forward GEN',forward)
 def badmp(e):
  for r in e[1]['proof']:
   if r['rule']=='MP':r['args'][0]=r['args'][1];return
 reject('MP major/minor confusion',badmp)
 def badh(e):
  for r in e[0]['proof']:
   if r['rule']=='H5':r['args'][1]=e[0]['parameters'][1];return
 reject('H5 witness change',badh)
 result={'status':'FINITE_REBASE_AND_SOURCE_CONTROLS_PASS','script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'inputs':inputs,'rebase':r,'public_interfaces':interfaces,'native_controls':negatives,'syntax':syntax_checks(),'scope':'No base97 replay, producer imports, packets or kernel builds. Universal mathematical review is in review.txt; original actual-verifier scope claim requires correction.','seconds':time.monotonic()-start}
 assert result['seconds']<25
 ap=argparse.ArgumentParser();ap.add_argument('--receipt');args=ap.parse_args()
 if args.receipt:
  p=HERE/args.receipt;assert p.parent.resolve()==HERE
  with p.open('x',encoding='utf-8') as f:json.dump(result,f,indent=2);f.write('\n')
 print(json.dumps({k:result[k] for k in ['status','seconds','native_controls','syntax']}));print('rows',[(t['rows'],t['reachable']) for t in r['templates']])
if __name__=='__main__':main()
