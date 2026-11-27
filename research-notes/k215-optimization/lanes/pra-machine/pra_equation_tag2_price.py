"""Price exactly one PRA253 formula E-tag change, retaining term tags."""
from pathlib import Path
import sys,json,hashlib,time
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent
sys.path.insert(0,str(L/'pra-runtime'));import pra_pa_driver as p
sys.path.insert(0,str(L/'q-machine'));import check_q_pa_words as w
s,sp=p.s,p.sp

def command_checks():
 m=13;w.M=m;w.heads=lambda D,H,c,d,h:[w.Code('head',(j,D,H,c))for j in range(12,0,-1)]+[2]
 w.gate=lambda c,D,H:0 if c==D or c==H else 268 if all(isinstance(x,int)for x in(c,D,H))else w.Code('gate',(c,D,H))
 w.POP=[w.AX(0,0,0)]+[w.SHIFT]*15;w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*13+[w.MP(0)];w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*14+[w.MP(0)]
 t,st,d,h,z,D,H,c,q=[w.var(x)for x in('t','st','d','h','z','D','H','c','q')]
 assert w.run(w.POP,(t,w.cons(z,st),d,h))==(t,st,0,z)
 assert w.run(w.PUSH,(t,st,d,h))==(0,w.cons(t,st),0,0)
 assert w.run(w.DISCARD,(t,st,0,0))==(0,st,0,0)
 for j in range(1,13):
  cmd=w.DISCARD+[w.AX(c,D,H)]+[w.SHIFT]*(j+1)+w.pops(m-j)
  assert w.run(cmd,(t,st,0,0))==(w.heads(D,H,c,0,0)[j-1],st,0,0)
 assert w.run(w.DISCARD+[w.AX(1,0,0)]+w.pops(14),(t,st,0,0))==(268,st,0,0)
 for ant in(0,1,w.var('ant_ge2',True)):
  cmd=[w.SHIFT,w.SHIFT,w.MP(q),w.AX(q,0,0)]+[w.SHIFT]*15
  assert w.run(cmd,(0,w.cons(ant,w.cons(w.I(ant,q),st)),0,0))==(None if ant==1 else(q,st,0,0))
 return 19

def main():
 t=time.monotonic();parent=L/'emitter-sharing/horn-rho-deletion/pra253/source.sites.json';raw=parent.read_bytes()
 assert hashlib.sha256(raw).hexdigest()=='f933d1d1e535bcf002fc172094014529af89240f615c91277dec459b2ea45e94'
 old=s.tree(json.loads(raw));orows=s.sites(old);og=s.graph_intervals(orows)
 tokens=[x for _,f in p.axioms for x in p.tokens(f)];oldword=sum((p.e.flat(p.mac[x])for x in tokens),())
 lo,hi=99,4027;assert len(oldword)==hi-lo and p.e.flat(old)[lo:hi]==oldword
 mac=dict(p.mac);mac['E']=mac['R'];assert mac['P']==p.mac['P']and mac['C']==p.mac['C']and mac['R']==p.mac['R']
 emitter=p.balance([mac[x]for x in tokens]);initial=sp.apply_closed_splices(old,{(lo,hi):emitter})
 p.e.mac=mac;new=p.optimize(initial,lo,lo+sp.size(emitter),tokens,width=1)
 rows=s.sites(new);ng=s.graph_intervals(rows);assert ng==s.graph_arithmetic(rows)[0]
 expected=p.e.flat(old)[:lo]+p.e.flat(emitter)+p.e.flat(old)[hi:]
 assert p.e.flat(new)==expected
 delta=sp.size(emitter)-(hi-lo);assert delta==-tokens.count('E')==-21
 def pos(i):
  if lo<=i<hi:assert i==lo;return lo
  return i if i<lo else i+delta
 count=0
 for i in list(range(lo))+list(range(hi,len(orows))):
  j=pos(i);assert rows[j][1:]==orows[i][1:]
  assert ng[j]==[og[i][0],[pos(v)for v in og[i][1]]];count+=1
 assert rows[:lo]==orows[:lo]
 def con(k,off,a,b):
  if isinstance(a,int)and isinstance(b,int):return k*((a+b)*(a+b+1)//2+b)+off
  return('C',k,off,a,b)
 env={'a':('sum','old_d','x'),'b':('sum','old_h','y'),'c':'selector'};off={'I':0,'E':2,'C':0,'P':3,'R':2}
 def encode(f):
  if isinstance(f,str):return int(f)if f.isdigit()else env[f]
  return con(4,off[f[0]],encode(f[1]),encode(f[2]))
 top=2;stack=['old_top']
 for token in tokens:
  if token in env:stack.append(top);top=env[token]
  elif token.isdigit():stack.append(top);top=int(token)
  else:top=con(4,off[token],stack.pop(),top)
 assert top==268 and stack==['old_top',2]+[encode(f)for _,f in p.axioms[:-1]]and len(stack)-1==13
 out=s.compact(rows);assert len(out)<300000
 file=H/'pra-equation-tag2.sites.json';file.write_bytes(out)
 report={'status':'PRA_EQUATION_TAG2_SOURCE_AND_COMMAND_CHECKS_PASS','parent_source_sha256':hashlib.sha256(raw).hexdigest(),'source':str(file),'source_sha256':hashlib.sha256(out).hexdigest(),'source_bytes':len(out),'old_metrics':s.metrics(old),'new_metrics':s.metrics(new),'emitter_span_old':[lo,hi],'emitter_span_new':[lo,hi+delta],'formula_E_occurrences':tokens.count('E'),'unchanged_term_tags':{'C':0,'P':3,'It':2},'old_formula_E_tag':3,'new_formula_E_tag':2,'target':10,'bridge':268,'outside_CFG_rows_checked':count,'prefix0_to99_exact':True,'m13_symbolic_composition_pass':True,'symbolic_command_identities':command_checks(),'seconds':time.monotonic()-t,'literal_state_count':None,'scope':'One formula-tag variant, exact source and command checks only. No allocation or literal runtime check. PRA253 unchanged.'}
 (H/'pra-equation-tag2-source.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
if __name__=='__main__':main()

