"""Generate finite acyclic-call binary-RAM ordinary-Q verifier."""
import json, importlib.util, hashlib
from pathlib import Path
ROOT=Path(__file__).parent
REF=ROOT.parent/'q218-review-20261127'/'ordinary_q_input_verifier.py'
assert hashlib.sha256(REF.read_bytes()).hexdigest()=='618ba424f7ab959cbf88ebe0f0c429d87d1103521df4f2205d73f0145c80f361'
s=importlib.util.spec_from_file_location('reference',REF);ref=importlib.util.module_from_spec(s);s.loader.exec_module(ref)
registers={'$zero','$n','$pos','$nodes','$remain','$blockStart'}
arrays={'F','NT','NA','NB','EQAX','QAX','PREV','PW','PR','FW','SW'}
functions={};constants={}
def C(n):
 k='$c'+str(n);constants[n]=k;registers.add(k);return k
class F:
 def __init__(self,name,params=()):
  self.name=name;self.params=[self.v(x) for x in params];self.out=self.v('out');self.code=[];self.labels={};self.serial=0;functions[name]=self
 def v(self,s):
  n=self.name+'.'+s;registers.add(n);return n
 def emit(self,*x):self.code.append(list(x))
 def mark(self,s):self.labels[s]=len(self.code)
 def label(self):self.serial+=1;return '_'+str(self.serial)
 def set(self,r,n):self.emit('set',r,n)
 def mov(self,r,s):self.emit('mov',r,s)
 def jump(self,l):self.emit('jmp',l)
 def eq(self,a,b,t,f):self.emit('eq',a,b,t,f)
 def lt(self,a,b,t,f):self.emit('lt',a,b,t,f)
 def guard(self,op,a,b,bad='bad'):
  l=self.label();self.emit(op,a,b,l,bad);self.mark(l)
 def le(self,a,b,bad='bad'):
  l=self.label();self.lt(b,a,bad,l);self.mark(l)
 def call(self,name,args,out):
  fn=functions[name];assert len(args)==len(fn.params)
  for a,b in zip(fn.params,args):self.mov(a,b)
  self.emit('call',name)
  if out!=fn.out:self.mov(out,fn.out)
 def ret(self,x):self.mov(self.out,x);self.emit('return')
 def nodefields(self,u,tag,a,b):
  for arr,r in [('NT',tag),('NA',a),('NB',b)]:self.emit('get',arr,u,r)
 def finish(self,bad='reject'):
  if 'bad' not in self.labels:
   self.mark('bad')
   if bad=='false':self.ret(C(0))
   else:self.emit('reject')
 def pack(self):
  out=[]
  for x in self.code:
   y=x.copy()
   for i in {'eq':[3,4],'lt':[3,4],'jmp':[1],'empty':[2,3],'bit':[1,2],'input_empty':[1,2]}.get(x[0],[]):
    if isinstance(y[i],str):y[i]=self.labels[y[i]]
   out.append(y)
  return {'name':self.name,'params':self.params,'out':self.out,'code':out}
for name,ps in [('gamma',()),('read',('stop',)),('block',('stop',)),('node',('tag','a','b')),('parse',('start','stop','kind')),('free',('root','x')),('subst',('a','x','term','target')),('pat0',('root',)),('pat1',('root',)),('pat2',('root',)),('pat3',('root',)),('pat5',('root',)),('row',('rule','root','as','ae','previous')),('main',())]:F(name,ps)
f=functions['gamma'];z=f.v('zeros');v=f.v('value')
f.set(z,0);f.set(v,1);f.mark('prefix');f.emit('bit','zero','one')
f.mark('zero');f.emit('dec','$remain');f.emit('inc',z);f.jump('prefix')
f.mark('one');f.emit('dec','$remain');f.mark('rest');f.eq(z,C(0),'done','digit')
f.mark('digit');f.emit('bit','d0','d1')
for b in (0,1):
 f.mark('d'+str(b));f.emit('dec','$remain');f.emit('shl',v,b);f.emit('dec',z);f.jump('rest')
f.mark('done');f.emit('dec',v);f.ret(v);f.finish()
f=functions['read'];stop=f.params[0]
f.guard('lt','$pos',stop);f.emit('get','F','$pos',f.out);f.emit('inc','$pos');f.emit('return');f.finish()
f=functions['block'];stop=f.params[0];n=f.v('n');room=f.v('room')
f.call('read',[stop],n);f.emit('sub',room,stop,'$pos');f.le(n,room)
f.mov('$blockStart','$pos');f.emit('add',f.out,'$pos',n);f.mov('$pos',f.out);f.emit('return');f.finish()
f=functions['node'];tag,a,b=f.params;i=f.v('i');t=f.v('t');x=f.v('x');y=f.v('y')
f.set(i,0);f.mark('loop');f.lt(i,'$nodes','check','new')
f.mark('check');f.nodefields(i,t,x,y);f.eq(t,tag,'ta','next');f.mark('ta');f.eq(x,a,'ab','next');f.mark('ab');f.eq(y,b,'found','next')
f.mark('found');f.ret(i);f.mark('next');f.emit('inc',i);f.jump('loop');f.mark('new')
for arr,r in [('NT',tag),('NA',a),('NB',b)]:f.emit('push',arr,r)
f.mov(f.out,'$nodes');f.emit('inc','$nodes');f.emit('return');f.finish()
# Parser frames are action, tag-or-kind, label, arity.
f=functions['parse'];start,stop,kind=f.params
act,tag,label,arity,raw,a,b,root=[f.v(x) for x in ('act','tag','label','arity','raw','a','b','root')]
def task(action,tag,label,arity):
 for r in (action,tag,label,arity):f.emit('push','PW',r)
def readtask(kind):task(C(0),C(kind),C(0),C(0))
def buildtask(tag,label,arity):task(C(1),C(tag),label,C(arity))
def leaf(tag,a=C(0),b=C(0)):
 f.call('node',[C(tag),a,b],root);f.emit('push','PR',root);f.jump('loop')
f.mov('$pos',start);f.emit('clear','PW');f.emit('clear','PR');task(C(0),kind,C(0),C(0))
f.mark('loop');f.emit('empty','PW','done','step');f.mark('step')
for r in (arity,label,tag,act):f.emit('pop','PW',r)
f.eq(act,C(1),'build','read')
f.mark('build');f.emit('pop','PR',b);f.eq(arity,C(2),'binary','unary')
f.mark('binary');f.emit('pop','PR',a);f.jump('make')
f.mark('unary');f.eq(tag,C(8),'quant','succ')
f.mark('quant');f.mov(a,label);f.jump('make')
f.mark('succ');f.mov(a,b);f.set(b,0)
f.mark('make');f.call('node',[tag,a,b],root);f.emit('push','PR',root);f.jump('loop')
f.mark('read');f.call('read',[stop],raw);f.eq(tag,C(0),'term','formula')
f.mark('term')
for num,dest in [(0,'var'),(1,'zero'),(2,'succread'),(3,'addread'),(4,'mulread')]:
 nxt=f.label();f.eq(raw,C(num),dest,nxt);f.mark(nxt)
f.jump('bad');f.mark('var');f.call('read',[stop],label);leaf(0,label)
f.mark('zero');leaf(1)
for name,tag_,arity_ in [('succread',2,1),('addread',3,2),('mulread',4,2)]:
 f.mark(name);buildtask(tag_,C(0),arity_)
 for _ in range(arity_):readtask(0)
 f.jump('loop')
f.mark('formula')
for num,dest in [(0,'false'),(1,'eqread'),(2,'impread'),(3,'allread')]:
 nxt=f.label();f.eq(raw,C(num),dest,nxt);f.mark(nxt)
f.jump('bad');f.mark('false');leaf(5)
for name,tag_,kind_ in [('eqread',6,0),('impread',7,1)]:
 f.mark(name);buildtask(tag_,C(0),2);readtask(kind_);readtask(kind_);f.jump('loop')
f.mark('allread');f.call('read',[stop],label);buildtask(8,label,1);readtask(1);f.jump('loop')
f.mark('done');f.guard('eq','$pos',stop);f.emit('pop','PR',root);f.emit('empty','PR','success','bad')
f.mark('success');f.ret(root);f.finish()


f=functions['free'];root,x=f.params;u,tag,a,b=[f.v(z) for z in ('u','tag','a','b')]
f.emit('clear','FW');f.emit('push','FW',root);f.mark('loop');f.emit('empty','FW','no','step')
f.mark('step');f.emit('pop','FW',u);f.nodefields(u,tag,a,b)
f.eq(tag,C(0),'var','notvar');f.mark('var');f.eq(a,x,'yes','loop')
f.mark('notvar');f.eq(tag,C(1),'loop','notzero');f.mark('notzero');f.eq(tag,C(5),'loop','notfalse')
f.mark('notfalse');f.eq(tag,C(8),'all','ordinary')
f.mark('all');f.eq(a,x,'loop','body');f.mark('body');f.emit('push','FW',b);f.jump('loop')
f.mark('ordinary');f.emit('push','FW',a);f.eq(tag,C(2),'loop','second')
f.mark('second');f.emit('push','FW',b);f.jump('loop')
f.mark('yes');f.ret(C(1));f.mark('no');f.ret(C(0));f.finish()
f=functions['subst'];source,x,term,target=f.params
u,v,ut,ua,ub,vt,va,vb,tmp=[f.v(z) for z in ('u','v','ut','ua','ub','vt','va','vb','tmp')]
f.emit('clear','SW');f.emit('push','SW',source);f.emit('push','SW',target)
f.mark('loop');f.emit('empty','SW','yes','step');f.mark('step');f.emit('pop','SW',v);f.emit('pop','SW',u)
f.nodefields(u,ut,ua,ub);f.nodefields(v,vt,va,vb)
f.eq(ut,C(0),'var','notvar');f.mark('var');f.eq(ua,x,'replace','identity')
f.mark('replace');f.guard('eq',v,term);f.jump('loop')
f.mark('identity');f.guard('eq',u,v);f.jump('loop')
f.mark('notvar');f.eq(ut,C(1),'identity','notzero');f.mark('notzero');f.eq(ut,C(5),'identity','compound')
f.mark('compound');f.guard('eq',ut,vt);f.eq(ut,C(8),'all','ordinary')
f.mark('all');f.guard('eq',ua,va);f.eq(ua,x,'identity','capture')
f.mark('capture');f.call('free',[term,ua],tmp);f.eq(tmp,C(0),'body','maycapture')
f.mark('maycapture');f.call('free',[ub,x],tmp);f.guard('eq',tmp,C(0))
f.mark('body');f.emit('push','SW',ub);f.emit('push','SW',vb);f.jump('loop')
f.mark('ordinary');f.emit('push','SW',ua);f.emit('push','SW',va);f.eq(ut,C(2),'loop','second')
f.mark('second');f.emit('push','SW',ub);f.emit('push','SW',vb);f.jump('loop')
f.mark('yes');f.ret(C(1));f.finish('false')
I=lambda a,b:(7,a,b);Q=lambda x,a:(8,x,a)
patterns={0:I('A',I('B','A')),1:I(I('A',I('B','C')),I(I('A','B'),I('A','C'))),2:I(I(I('A','B'),'A'),'A'),3:I((5,),'A'),5:I(Q('x',I('A','B')),I(Q('x','A'),Q('x','B')))}
for num,pat in patterns.items():
 f=functions['pat'+str(num)];env={};counter=[0]
 def walk(p,u):
  if isinstance(p,str):
   if p in env:f.guard('eq',u,env[p])
   else:env[p]=f.v('var'+p);f.mov(env[p],u)
   return
  counter[0]+=1;tag=f.v('tag'+str(counter[0]));f.emit('get','NT',u,tag);f.guard('eq',tag,C(p[0]))
  for i,child in enumerate(p[1:]):
   counter[0]+=1;r=f.v('child'+str(counter[0]));f.emit('get','NA' if i==0 else 'NB',u,r);walk(child,r)
 walk(pat,f.params[0]);f.ret(C(1));f.finish('false')
f=functions['row'];rule,root,as_,ae,previous=f.params
alen,ut,ua,ub,vt,va,vb,tmp,t,idx,jdx,major,minor,annpos=[f.v(z) for z in ('alen','ut','ua','ub','vt','va','vb','tmp','t','idx','jdx','major','minor','annpos')]
f.emit('sub',alen,ae,as_);f.nodefields(root,ut,ua,ub)
for num in range(11):
 nxt=f.label();f.eq(rule,C(num),'r'+str(num),nxt);f.mark(nxt)
f.jump('bad')
for num in (0,1,2,3,5):
 f.mark('r'+str(num));f.guard('eq',alen,C(0));f.call('pat'+str(num),[root],tmp);f.ret(tmp)
f.mark('r4');f.guard('lt',C(0),alen);f.emit('get','F',as_,tmp);f.mov(idx,alen);f.emit('dec',idx);f.guard('eq',tmp,idx)
f.mov(annpos,as_);f.emit('inc',annpos);f.call('parse',[annpos,ae,C(0)],t)
f.guard('eq',ut,C(7));f.nodefields(ua,vt,va,vb);f.guard('eq',vt,C(8));f.call('subst',[vb,va,t,ub],tmp);f.ret(tmp)
f.mark('r6');f.guard('eq',alen,C(0));f.guard('eq',ut,C(7));f.nodefields(ub,vt,va,vb);f.guard('eq',vt,C(8));f.guard('eq',vb,ua);f.call('free',[ua,va],tmp);f.guard('eq',tmp,C(0));f.ret(C(1))
for num,bank,nb in [(7,'EQAX',6),(8,'QAX',7)]:
 f.mark('r'+str(num));f.guard('eq',alen,C(1));f.emit('get','F',as_,idx);f.guard('lt',idx,C(nb));f.emit('get',bank,idx,tmp);f.guard('eq',root,tmp);f.ret(C(1))
for num in (9,10):
 f.mark('r'+str(num));f.guard('eq',alen,C(2));f.emit('get','F',as_,idx);f.mov(annpos,as_);f.emit('inc',annpos);f.emit('get','F',annpos,jdx)
 f.guard('lt',idx,previous);f.emit('get','PREV',idx,major)
 if num==9:
  f.guard('lt',jdx,previous);f.emit('get','PREV',jdx,minor);f.nodefields(major,vt,va,vb)
  f.guard('eq',vt,C(7));f.guard('eq',va,minor);f.guard('eq',vb,root)
 else:
  f.guard('eq',ut,C(8));f.guard('eq',ua,jdx);f.guard('eq',ub,major)
 f.ret(C(1))
f.finish('false')
f=functions['main']
count,left,nrows,rowend,rowstart,rule,fs,fe,root,as_,ae,previous,tmp,remaining=[f.v(z) for z in ('count','left','nrows','rowend','rowstart','rule','fs','fe','root','as','ae','previous','tmp','remaining')]
f.mov('$remain','$n');f.emit('bit','bad','marker');f.mark('marker');f.emit('dec','$remain');f.call('gamma',[],count);f.le(count,'$remain')
f.mov(left,count);f.mark('fields');f.eq(left,C(0),'fields_done','field')
f.mark('field');f.call('gamma',[],tmp);f.emit('push','F',tmp);f.emit('dec',left);f.jump('fields')
f.mark('fields_done');f.emit('input_empty','bank','bad');f.mark('bank')
ar=ref.Arena();false,eqs,qs=ref.fixed_axioms(ar)
for node in ar.nodes:
 vals=list(node)+[0]*(3-len(node))
 for bank,vv in zip(('NT','NA','NB'),vals):f.emit('push',bank,C(vv))
f.set('$nodes',len(ar.nodes))
for bank,items in [('EQAX',eqs),('QAX',qs)]:
 for vv in items:f.emit('push',bank,C(vv))
f.set('$pos',0);f.set(previous,0);f.call('read',[count],nrows);f.guard('lt',C(0),nrows)
f.emit('sub',remaining,count,'$pos');f.le(nrows,remaining)
f.mark('rows');f.eq(nrows,C(0),'done','row')
f.mark('row');f.call('block',[count],rowend);f.mov(rowstart,'$blockStart');f.mov('$pos',rowstart)
f.call('read',[rowend],rule);f.call('block',[rowend],fe);f.mov(fs,'$blockStart');f.call('parse',[fs,fe,C(1)],root)
f.call('block',[rowend],ae);f.mov(as_,'$blockStart');f.guard('eq','$pos',rowend)
f.call('row',[rule,root,as_,ae,previous],tmp);f.guard('eq',tmp,C(1));f.mov('$pos',rowend)
f.emit('push','PREV',root);f.emit('inc',previous);f.emit('dec',nrows);f.jump('rows')
f.mark('done');f.guard('eq','$pos',count);f.guard('eq',root,C(false));f.emit('accept');f.finish()
prefix=[['set',name,n] for n,name in sorted(constants.items())]
f.code=prefix+f.code;f.labels={k:v+len(prefix) for k,v in f.labels.items()}
spec={'format':'Q-binary-RAM-v1','registers':sorted(registers),'arrays':sorted(arrays),'functions':[x.pack() for x in functions.values()],'entry':'main','widthPadding':16,'referenceSha256':hashlib.sha256(REF.read_bytes()).hexdigest(),'fixedNodes':len(ar.nodes),'falseId':false}
(ROOT/'q_verifier_ram.json').write_text(json.dumps(spec,separators=(',',':'))+'\n')
print(json.dumps({'registers':len(registers),'arrays':len(arrays),'functions':len(functions),'instructions':sum(len(x.code) for x in functions.values()),'fixedNodes':len(ar.nodes),'sha256':hashlib.sha256((ROOT/'q_verifier_ram.json').read_bytes()).hexdigest()}))
