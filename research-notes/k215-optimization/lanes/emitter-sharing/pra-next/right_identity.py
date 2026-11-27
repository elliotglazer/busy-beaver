from pathlib import Path
import sys,json,hashlib,time
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent.parent
sys.path[:0]=[str(L/'pra-machine'),str(L/'pra-runtime')]
import pra12_calibration as old
from check_pra12_calibration import Check
import pra_pa_driver as src
class Proof(old.Proof):
 def axiom(self,i,a,b,c):
  return self.E(self.C(self.S,self.I),self.S) if i==1 else super().axiom(i,a,b,c)
 def refl(self,a):
  p=self.ax(3,a,self.Z);return self.common(p,p)
 def chain(self,*ps):
  r=ps[0]
  for p in ps[1:]:r=self.trans(r,p)
  return r
 def leftid(self,x):
  eq=[]
  for j,pr in [(3,self.L),(4,self.R)]:
   eq.append(self.chain(self.sym(self.ax(0,pr,self.I,x)),self.left(self.ax(j,self.L,self.R),x)))
  return self.mp(self.mp(self.ax(10,self.C(self.I,x),x),eq[0]),eq[1])
 def composition_rightid(self,a,b,ra,rb):
  return self.chain(self.ax(0,a,b,self.I),self.right(a,rb))
 def pair_rightid(self,a,b,ra,rb):
  return self.chain(self.distro(a,b,self.I),self.pair_cong(ra,rb))
 def base_rightids(self):
  out={self.Z:self.ax(2,self.I),self.S:self.ax(1),self.L:self.ax(3,self.L,self.R),self.R:self.ax(4,self.L,self.R)}
  out[self.I]=self.pair_rightid(self.L,self.R,out[self.L],out[self.R])
  sl=self.C(self.S,self.L);out[sl]=self.composition_rightid(self.S,self.L,out[self.S],out[self.L])
  out[self.T]=self.pair_rightid(sl,self.R,out[sl],out[self.R])
  return out
 def iter_rightid(self,a,b,td):
  t=self.It(a,b);h=self.C(t,self.I)
  base=self.chain(self.ax(0,t,self.I,self.B),self.right(t,self.leftid(self.B)),self.ax(5,a,b))
  step=self.chain(self.ax(0,t,self.I,self.T),self.right(t,self.leftid(self.T)),self.right(t,self.sym(td)),self.sym(self.ax(0,t,self.T,self.I)),self.left(self.ax(6,a,b),self.I),self.ax(0,b,t,self.I))
  return self.unique(base,step,h,a,b)
p=Proof();a,b=p.V('a'),p.V('b');br=p.base_rightids()
ra=p.premise(p.C(a,p.I),a);rb=p.premise(p.C(b,p.I),b)
facts={'left_identity':p.leftid(a),'successor_right_identity':br[p.S],'zero_right_identity':br[p.Z],'left_projection_right_identity':br[p.L],'right_projection_right_identity':br[p.R],'composition_rule':p.composition_rightid(a,b,ra,rb),'pair_rule':p.pair_rightid(a,b,ra,rb),'iteration_right_identity':p.iter_rightid(a,b,br[p.T])}
cert={'format':'PRA-right-identity-specialization-v1','nodes':p.a.nodes,'proof':p.rows,'premises':p.premises,'conclusions':{k:{'line':v,'formula':p.values[v]}for k,v in facts.items()}}
# Replay the stored certificate against the modified emitted formulas, without proof methods.
class Replay(Check):
 def schema(self,i,a,b,c):
  if i==1:
   S=self.put('S');I=self.P(self.put('L'),self.put('R'));return self.E(self.C(S,I),S)
  return super().schema(i,a,b,c)
c=Replay(cert);vals=[];deps=[]
for n,row in enumerate(cert['proof']):
 if row[0]=='AX':v=c.schema(*row[1:]);d=set()
 elif row[0]=='PREM':v=cert['premises'][row[1]];d={row[1]}
 else:
  assert row[0]=='MP' and all(0<=j<n for j in row[1:]);major=c.nodes[vals[row[1]]];assert major[0]=='Imp'and major[1]==vals[row[2]];v=major[2];d=deps[row[1]]|deps[row[2]]
 vals.append(v);deps.append(d)
for k,q in cert['conclusions'].items():assert vals[q['line']]==q['formula'];q['premise_dependencies']=sorted(deps[q['line']])
assert not cert['conclusions']['iteration_right_identity']['premise_dependencies']
for name in facts:
 if name not in ('composition_rule','pair_rule'):assert not deps[facts[name]]
cp=H/'right-identity-certificate.json';cp.write_text(json.dumps(cert,separators=(',',':'))+'\n')
report={'status':'PASS_SCHEMATIC_AX_MP_REPLAY','proof_rows':len(vals),'nodes':len(c.nodes),'certificate_sha256':hashlib.sha256(cp.read_bytes()).hexdigest(),'conclusions':cert['conclusions'],'scope':'One ground successor right-identity axiom replaces schema; uniform structural induction recovers named-term instances. No machine allocation or kernel theorem.'}
(H/'right-identity-proof-result.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items()if k!='conclusions'}),flush=True)
# Exactly one bounded source price, with unchanged accepted baseline and constructor coding.
s,sp,e=src.s,src.sp,src.e;parent=L/'pra-machine/pra-equation-tag2.sites.json';raw=parent.read_bytes();assert hashlib.sha256(raw).hexdigest()=='8e5ba4b8cdc859fe62a173dfe7f0e36e2926ed17986e7e6b3bb3619a683e5118'
base=s.tree(json.loads(raw));oldrows=s.sites(base);og=s.graph_intervals(oldrows)
axioms=list(src.axioms);assert axioms[1][0]=='right_id';axioms[1]=['successor_right_id',['E',['C','1',['P','5','9']],'1']]
mac=dict(src.mac);mac['E']=mac['R'];tokens=[t for _,f in axioms for t in src.tokens(f)];emitter=src.balance([mac[t]for t in tokens]);delta=sp.size(emitter)-3907
initial=sp.apply_closed_splices(base,{(99,4006):emitter});e.mac=mac;t0=time.monotonic();out=src.optimize(initial,99,99+sp.size(emitter),tokens,width=1,zero_bound=6);rows=s.sites(out);g=s.graph_intervals(rows)
assert e.flat(out)==e.flat(base)[:99]+e.flat(emitter)+e.flat(base)[4006:];assert g==s.graph_intervals(s.sites(initial))==s.graph_arithmetic(rows)[0]
def pos(i):
 if 99<=i<4006:assert i==99;return 99
 return i if i<99 else i+delta
for i in list(range(99))+list(range(4006,len(oldrows))):assert rows[pos(i)][1:]==oldrows[i][1:] and g[pos(i)]==[og[i][0],[pos(j)for j in og[i][1]]]
assert rows[:99]==oldrows[:99]
raw=s.compact(rows);dest=H/'successor-right-id.sites.json';dest.write_bytes(raw);bad=[i for i,(path,op,arg)in enumerate(rows)if op=='CI'and arg==1 and path.endswith('000000')]
r={'status':'EXACT_SOURCE_PRICE','source':str(dest),'source_sha256':hashlib.sha256(raw).hexdigest(),'metrics':s.metrics(out),'raw_metrics':s.metrics(initial),'primitive_delta':delta,'CI1_bad':bad,'exact_word_and_CFG':True,'prefix0_to99_exact':True,'seconds':time.monotonic()-t0,'axioms':axioms,'allocated':False}
(H/'right-identity-source-result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items()if k!='axioms'}),flush=True)
