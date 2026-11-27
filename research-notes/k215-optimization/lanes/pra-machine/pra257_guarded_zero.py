"""Price exactly one guarded-zero replacement; preserve PRA257 references."""
from pathlib import Path
import sys,json,hashlib,time
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent
sys.path.insert(0,str(L/'pra-runtime'))
import pra_pa_driver as a
s,sp=a.s,a.sp
I=lambda x,y:('I',x,y)
assert a.axes[2][1]==['E',['C','0','a'],'0']
guarded=I(I(a.axes[2][1],a.F),'1')
newaxes=a.axes[:2]+a.axes[3:]+[['guarded_zero',guarded]]
assert len(newaxes)==12

def build(axes):
 ts=[t for _,f in axes for t in a.tokens(f)]
 emitter=a.balance([a.mac[t]for t in ts]);source=sp.apply_closed_splices(a.e.tree,{(503,3658):emitter})
 a.e.mac=a.mac
 out=a.optimize(source,503,503+sp.size(emitter),ts,width=1)
 assert s.graph_intervals(s.sites(out))==s.graph_intervals(s.sites(source))
 out=sp.apply_closed_splices(out,{(50,131):a.mac['2']});rows=s.sites(out)
 assert s.graph_intervals(rows)==s.graph_arithmetic(rows)[0]
 old={p:(o,k)for p,o,k in a.e.rows if not p.startswith('10101001')}
 new={p:(o,k)for p,o,k in rows if not p.startswith('10101001')};assert old==new
 # Check the exact instruction word against its explicit unoptimized emitter.
 explicit=sp.apply_closed_splices(source,{(50,131):a.mac['2']})
 assert [(r[1],r[2])for r in rows]==[(r[1],r[2])for r in s.sites(explicit)]
 return out,rows,ts

def succ(x):return x+1 if isinstance(x,int)else w.Code('successor',(x,))
def different(x,y):
 if x==y:return False
 if isinstance(x,int)and isinstance(y,int):return x!=y
 if isinstance(x,w.Code)and x.kind=='successor'and(y==0 or y==x.args[0]):return True
 if isinstance(y,w.Code)and y.kind=='successor'and(x==0 or x==y.args[0]):return True
 return None

def n(x):
 if isinstance(x,int):return a.enc(guarded,{'a':x},True)
 return w.I(w.I(w.Code('head',('A',x)),11),1)

def gate(c,D,Hh):
 dc,dh=different(c,D),different(c,Hh)
 if dc is False or dh is False:return 0
 if dc is True and dh is True:return n(D)
 return w.Code('gate',(c,D,Hh))

def command_checks():
 w.M=13;w.heads=lambda D,Hh,c,d,h:[w.Code('head',(j,D,Hh,c))for j in range(11,0,-1)]+[w.Code('rho',(D,c,Hh,d)),2]
 w.gate=gate;w.POP=[w.AX(0,0,0)]+[w.SHIFT]*15;w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*13+[w.MP(0)];w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*14+[w.MP(0)]
 t,st,d,h,ant,D,Hh,c,b=[w.var(v)for v in('t','st','d','h','ant','D','H','c','b')]
 assert w.run(w.POP,(t,w.cons(ant,st),d,h))==(t,st,0,ant)
 assert w.run(w.PUSH,(t,st,d,h))==(0,w.cons(t,st),0,0)
 assert w.run(w.DISCARD,(t,st,0,0))==(0,st,0,0)
 checks=3
 for j in range(1,12):
  word=w.DISCARD+[w.AX(c,D,Hh)]+[w.SHIFT]*(j+1)+w.pops(w.M-j)
  assert w.run(word,(t,st,0,0))==(w.heads(D,Hh,c,0,0)[j-1],st,0,0);checks+=1
 for x in(0,1,17,w.var('arbitrary_a')):
  word=w.DISCARD+[w.AX(succ(x),x,0)]+w.pops(14)
  assert w.run(word,(t,st,0,0))==(n(x),st,0,0);checks+=1
 for u in(0,w.var('u',positive=True)):
  x=w.var('x');word=w.DISCARD+([]if u==0 else[w.MP(u)])+[w.AX(b,x,c)]+[w.SHIFT]*13+w.POP
  assert w.run(word,(t,st,0,0))==(w.Code('rho',(w.add(u,x),b,c,u)),st,0,0);checks+=1
 for ant in(0,1,w.var('a>=2',positive=True)):
  word=[w.SHIFT,w.SHIFT,w.MP(b),w.AX(b,0,0)]+[w.SHIFT]*15
  assert w.run(word,(0,w.cons(ant,w.cons(w.I(ant,b),st)),0,0))==(None if ant==1 else(b,st,0,0));checks+=1
 return checks

def composition(ts):
 def C(k,off,x,y):
  if isinstance(x,int)and isinstance(y,int):return k*((x+y)*(x+y+1)//2+y)+off
  return('C',k,off,x,y)
 env={'a':('sum','old_d','x'),'b':('sum','old_h','y'),'c':'selector'}
 offsets={'C':0,'I':0,'P':3,'E':3,'R':2}
 def enc(f):
  if isinstance(f,str):return int(f)if f.isdigit()else env[f]
  return C(4,offsets[f[0]],enc(f[1]),enc(f[2]))
 top='rho8';stack=['old_top',2]
 for token in ts:
  if token in env:stack.append(top);top=env[token]
  elif token.isdigit():stack.append(top);top=int(token)
  else:top=C(4,offsets[token],stack.pop(),top)
 assert top==enc(guarded)
 assert stack==['old_top',2,'rho8']+[enc(f)for _,f in newaxes[:-1]]
 assert len(stack)-1==13
 return {'parameter_a':'old_d+x','parameter_b':'old_h+y','parameter_c':'selector','stacked_heads':13,'all_unguarded_rows':11,'guarded_top':'(E(C(Z,a),Z)->E(Z,S))->1'}

def main():
 beg=time.monotonic();baseline,_,_=build(a.axioms);raw=s.compact(s.sites(baseline))
 h=hashlib.sha256(raw).hexdigest();assert h=='58573c8f074c845c369c81b4ea826aca7277911c08fcdd8d385cc6c649a7448e'
 candidate,rows,ts=build(newaxes);raw=s.compact(rows);assert len(raw)<300000
 out=H/'pra257-guarded-zero.sites.json';out.write_bytes(raw)
 report={'status':'SOURCE_PRICE_AND_COMMAND_CHECKS_ONLY','baseline_source_sha256':h,'baseline_metrics':s.metrics(baseline),'candidate_source_sha256':hashlib.sha256(raw).hexdigest(),'candidate_metrics':s.metrics(candidate),'candidate_bytes':len(raw),'candidate_axioms':newaxes,'symbolic_command_identities':command_checks(),'source_composition':composition(ts),'seconds':time.monotonic()-beg,'literal_state_count':None,'scope':'One candidate only. No allocation, startup or literal runtime checked. Existing257-state reference unchanged.'}
 (H/'pra257-guarded-zero-source.json').write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps({k:v for k,v in report.items()if k!='candidate_axioms'}),flush=True)
if __name__=='__main__':
 sys.path.insert(0,str(L/'q-machine'));import check_q_pa_words as w
 main()
