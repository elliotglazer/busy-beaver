"""Independent source/command review for removing PRA254's duplicate dummy."""
from pathlib import Path
import hashlib,json,sys
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as b
sys.path.insert(0,str(L/'q-machine'));import check_q_pa_words as w
oldfile=L/'emitter-sharing/horn-rho-replacement/pra254/source.sites.json'
newfile=L/'emitter-sharing/horn-rho-deletion/pra-readers-only-local.sites.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()

def main():
 assert sha(oldfile)=='6b04896c3cac1d28294fdb8f3957549c6c6abdc527d830569cc498f55e0d960b'
 assert sha(newfile)=='f933d1d1e535bcf002fc172094014529af89240f615c91277dec459b2ea45e94'
 old=json.loads(oldfile.read_text());new=json.loads(newfile.read_text())
 ot,nt=b.s.tree(old),b.s.tree(new);og,ng=b.s.graph_intervals(old),b.s.graph_intervals(new)
 assert ng==b.s.graph_arithmetic(new)[0]
 assert b.flat(nt)==b.flat(ot)[:99]+b.flat(ot)[120:]
 def move(k):
  if k<99:return k
  assert k>=120
  return k-21
 unchanged=0
 for k in list(range(71))+list(range(120,len(old))):
  j=move(k);assert new[j][1:]==old[k][1:]
  assert ng[j]==[og[k][0],[move(x)for x in og[k][1]]]
  unchanged+=1
 rg=b.s.graph_intervals(b.rows)
 for ref,pos in((131,71),(224,85)):
  for k in range(14):
   op,ds=rg[ref+k];assert ng[pos+k]==[op,[pos+x-ref for x in ds]]
 # The twelve actual emitters and final bridge are unchanged, as is dummy1.
 assert new[50:71]==old[50:71]
 m=13;w.M=m
 w.heads=lambda D,Hh,c,d,h:[w.Code('head',(j,D,Hh,c))for j in range(12,0,-1)]+[2]
 w.gate=lambda c,D,Hh:0 if c==D or c==Hh else 316 if all(isinstance(x,int)for x in(c,D,Hh))else w.Code('gate',(c,D,Hh))
 w.POP=[w.AX(0,0,0)]+[w.SHIFT]*15
 w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*13+[w.MP(0)]
 w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*14+[w.MP(0)]
 t,st,d,h,z,D,Hh,c,q=[w.var(x)for x in('t','st','d','h','z','D','H','c','q')]
 assert w.run(w.POP,(t,w.cons(z,st),d,h))==(t,st,0,z)
 assert w.run(w.PUSH,(t,st,d,h))==(0,w.cons(t,st),0,0)
 assert w.run(w.DISCARD,(t,st,0,0))==(0,st,0,0)
 checks=3
 for j in range(1,13):
  cmd=w.DISCARD+[w.AX(c,D,Hh)]+[w.SHIFT]*(j+1)+w.pops(m-j)
  assert w.run(cmd,(t,st,0,0))==(w.heads(D,Hh,c,0,0)[j-1],st,0,0);checks+=1
 assert w.run(w.DISCARD+[w.AX(1,0,0)]+w.pops(14),(t,st,0,0))==(316,st,0,0);checks+=1
 for ant in(0,1,w.var('antecedent_ge2',True)):
  cmd=[w.SHIFT,w.SHIFT,w.MP(q),w.AX(q,0,0)]+[w.SHIFT]*15
  assert w.run(cmd,(0,w.cons(ant,w.cons(w.I(ant,q),st)),0,0))==(None if ant==1 else(q,st,0,0));checks+=1
 # A deliberately stale m14 POP must not satisfy its former contract.
 wrong=w.run([w.AX(0,0,0)]+[w.SHIFT]*16,(2,w.cons(3,w.cons(4,st)),0,0))
 assert wrong!=(2,w.cons(4,st),0,3)
 refs=L/'bb196-lean-build/pa196'
 report={'status':'PRA_SINGLE_DUMMY_SOURCE_COMMAND_REVIEW_PASS','accepted_source_sha256':sha(oldfile),'candidate_source':str(newfile),'candidate_source_sha256':sha(newfile),'removed_old_span':[99,120],'readers_new_spans':[[71,85],[85,99]],'matched_reader_rows':28,'unchanged_outside_rows':unchanged,'exact_word_and_CFG':True,'original_dummy_unchanged':True,'twelve_emitters_and_bridge_unchanged':True,'m':13,'symbolic_command_identities':checks,'POP':'AX(0,0,0); Shift^15','PUSH':'AX(0,0,0); Shift^13; MP(0)','DISCARD':'MP(1); AX(1,0,0); Shift^14; MP(0)','bridge_selector':'DISCARD; AX(1,0,0); POP^14','stale_m14_POP_rejected':True,'reader_contract_sha256':sha(refs/'PA196/Source/Readers.lean'),'macro_semantics_sha256':sha(refs/'M6/Source/AXMacro.lean'),'scope':'Independent exact source/readers/command review. No allocation or literal runtime check; acceptedPRA254 preserved.'}
 (H/'pra-single-dummy-review.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
if __name__=='__main__':main()

