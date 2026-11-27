from pathlib import Path
import sys,json,hashlib,time
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent.parent;sys.path[:0]=[str(L/'pra-machine'),str(L/'pra-runtime')]
import pra12_calibration as old
from check_pra12_calibration import Check
import pra_pa_driver as src
class Proof(old.Proof):
 def axiom(self,i,a,b,c):
  assert i!=1,'Deleted right-identity axiom used';return super().axiom(i,a,b,c)
 def refl(self,a):
  p=self.ax(3,a,self.Z);return self.common(p,p)
 def chain(self,*ps):
  r=ps[0]
  for p in ps[1:]:r=self.trans(r,p)
  return r
 def leftid(self,x):
  eq=[]
  for j,pr in [(3,self.L),(4,self.R)]:eq.append(self.chain(self.sym(self.ax(0,pr,self.I,x)),self.left(self.ax(j,self.L,self.R),x)))
  return self.mp(self.mp(self.ax(10,self.C(self.I,x),x),eq[0]),eq[1])
p=Proof();a=p.V('a');t=p.It(a,p.Z)
bri=p.chain(p.distro(p.Z,p.I,p.I),p.pair_cong(p.ax(2,p.I),p.leftid(p.I)))
base=p.ax(5,a,p.Z)
rid=p.chain(p.sym(p.left(base,p.I)),p.ax(0,t,p.B,p.I),p.right(t,bri),base)
assert p.eq(rid)==(p.C(a,p.I),a) and not p.premises
cert={'format':'PRA-right-identity-deletion-v1','nodes':p.a.nodes,'proof':p.rows,'premises':[],'conclusion':{'line':rid,'formula':p.values[rid]}}
c=Check(cert);values=[];used=set()
for n,row in enumerate(cert['proof']):
 if row[0]=='AX':assert row[1]!=1;v=c.schema(*row[1:]);used.add(row[1])
 else:
  assert row[0]=='MP'and all(0<=j<n for j in row[1:]);major=c.nodes[values[row[1]]];assert major[0]=='Imp'and major[1]==values[row[2]];v=major[2]
 values.append(v)
assert values[rid]==c.E(c.C(c.put('parameter','a'),c.P(c.put('L'),c.put('R'))),c.put('parameter','a'))
cp=H/'delete-right-id-certificate.json';cp.write_text(json.dumps(cert,separators=(',',':'))+'\n')
pr={'status':'PASS_NO_PREMISE_AX_MP_REPLAY','proof_rows':len(values),'nodes':len(c.nodes),'axiom_indices_used':sorted(used),'deleted_index':1,'certificate_sha256':hashlib.sha256(cp.read_bytes()).hexdigest(),'generic_parameter':'a','conclusion':'E(C(a,P(L,R)),a)'}
(H/'delete-right-id-proof-result.json').write_text(json.dumps(pr,indent=2)+'\n');print(json.dumps(pr),flush=True)
s,sp,e=src.s,src.sp,src.e;parent=L/'pra-machine/pra-equation-tag2.sites.json';raw=parent.read_bytes();assert hashlib.sha256(raw).hexdigest()=='8e5ba4b8cdc859fe62a173dfe7f0e36e2926ed17986e7e6b3bb3619a683e5118'
base=s.tree(json.loads(raw));oldrows=s.sites(base);og=s.graph_intervals(oldrows);mac=dict(src.mac);mac['E']=mac['R']
row_words=[tuple(op for t in src.tokens(f) for op in e.flat(mac[t]))for _,f in src.axioms];assert sum(row_words,())==e.flat(base)[99:4006]
cut_a=99+len(row_words[0]);cut_b=cut_a+len(row_words[1]);axioms=[x for j,x in enumerate(src.axioms)if j!=1]
tokens=[t for _,f in axioms for t in src.tokens(f)];emitter=src.balance([mac[t]for t in tokens]);delta=sp.size(emitter)-3907
initial=sp.apply_closed_splices(base,{(99,4006):emitter});e.mac=mac;t0=time.monotonic();out=src.optimize(initial,99,99+sp.size(emitter),tokens,width=1,zero_bound=6);rows=s.sites(out);g=s.graph_intervals(rows)
assert e.flat(out)==e.flat(base)[:cut_a]+e.flat(base)[cut_b:];assert g==s.graph_intervals(s.sites(initial))==s.graph_arithmetic(rows)[0]
def pos(i):
 if cut_a<=i<cut_b:assert i==cut_a;return cut_a
 return i if i<cut_a else i+delta
unchanged=0
for i in list(range(cut_a))+list(range(cut_b,len(oldrows))):
 assert rows[pos(i)][1:]==oldrows[i][1:]and g[pos(i)]==[og[i][0],[pos(j)for j in og[i][1]]];unchanged+=1
assert rows[:99]==oldrows[:99]
raw=s.compact(rows);dest=H/'delete-right-id.sites.json';dest.write_bytes(raw);bad=[i for i,(path,op,arg)in enumerate(rows)if op=='CI'and arg==1 and path.endswith('000000')]
r={'status':'EXACT_SOURCE_PRICE','source':str(dest),'source_sha256':hashlib.sha256(raw).hexdigest(),'metrics':s.metrics(out),'raw_metrics':s.metrics(initial),'removed_old_span':[cut_a,cut_b],'primitive_delta':delta,'CI1_bad':bad,'unchanged_word_and_CFG_rows':unchanged,'prefix0_to99_exact':True,'seconds':time.monotonic()-t0,'axioms':axioms,'allocated':False}
# New m12 command words, actual retained head order including the fixed bridge268.
sys.path.insert(0,str(L/'q-machine'));import check_q_pa_words as w
w.M=12;w.heads=lambda D,Hh,c,d,h:[w.Code('head',(j,D,Hh,c))for j in range(11,0,-1)]+[2]
w.gate=lambda c,D,Hh:0 if c==D or c==Hh else 268 if all(isinstance(x,int)for x in(c,D,Hh))else w.Code('gate',(c,D,Hh))
w.POP=[w.AX(0,0,0)]+[w.SHIFT]*14;w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*12+[w.MP(0)];w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*13+[w.MP(0)]
t,st,d,h,z,D,Hh,c,q=[w.var(x)for x in('t','st','d','h','z','D','H','c','q')]
assert w.run(w.POP,(t,w.cons(z,st),d,h))==(t,st,0,z)
assert w.run(w.PUSH,(t,st,d,h))==(0,w.cons(t,st),0,0)
assert w.run(w.DISCARD,(t,st,0,0))==(0,st,0,0);checks=3
for j in range(1,12):
 cmd=w.DISCARD+[w.AX(c,D,Hh)]+[w.SHIFT]*(j+1)+w.pops(12-j)
 assert w.run(cmd,(t,st,0,0))==(w.heads(D,Hh,c,0,0)[j-1],st,0,0);checks+=1
assert w.run(w.DISCARD+[w.AX(1,0,0)]+w.pops(13),(t,st,0,0))==(268,st,0,0);checks+=1
for ant in(0,1,w.var('antecedent_ge2',True)):
 cmd=[w.SHIFT,w.SHIFT,w.MP(q),w.AX(q,0,0)]+[w.SHIFT]*14
 assert w.run(cmd,(0,w.cons(ant,w.cons(w.I(ant,q),st)),0,0))==(None if ant==1 else(q,st,0,0));checks+=1
r['m12_command_identities']=checks;r['retained_old_axiom_indices']=[i for i in range(12)if i!=1]
(H/'delete-right-id-source-result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items()if k!='axioms'}),flush=True)

