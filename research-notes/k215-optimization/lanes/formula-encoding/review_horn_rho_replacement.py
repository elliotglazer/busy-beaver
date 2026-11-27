"""Independent source audit of Horn rho8-to-dummy2 prefix replacements."""
from pathlib import Path
import hashlib,json,sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;LANES=HERE.parent
sys.path.insert(0,str(HERE/'pa196-backend'))
import baseline as base
sys.path.insert(0,str(LANES/'q-machine'))
import check_q_pa_words as w
s=base.s
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
newdir=LANES/'emitter-sharing/horn-rho-replacement'
items=[('pra',12,316,LANES/'pra-runtime/pra-native-pa.sites.json','58573c8f074c845c369c81b4ea826aca7277911c08fcdd8d385cc6c649a7448e','d8191dbb92b701f31d399530bb779bbcf58ecc4e7bbe4dfe4850ece14054e02c'),('efa',20,7324,LANES/'efa-runtime/efa-native-pa-safe.sites.json','01ee9cce7fc4c6136de62b127ac9b84661b087e948b52b31fdb20566117c7ccb','d45fcd4869e2a2461190fd98fcdcc2e98f6f022b012ed7e15e0f62baf9326100')]
reference_cfg=s.graph_intervals(base.rows)
results=[]
for name,n,bridge,oldfile,oldhash,newhash in items:
 newfile=newdir/(name+'-rho-dummy2.sites.json')
 assert sha(oldfile)==oldhash and sha(newfile)==newhash
 oldrows=json.loads(oldfile.read_text());newrows=json.loads(newfile.read_text())
 oldtree=s.tree(oldrows);newtree=s.tree(newrows)
 oldcfg=s.graph_intervals(oldrows);newcfg=s.graph_intervals(newrows)
 assert newcfg==s.graph_arithmetic(newrows)[0]
 def outside(k):
  if k<=71:return k
  assert k>=443
  return k-323
 unchanged=0
 for i in list(range(71))+list(range(443,len(oldrows))):
  j=outside(i)
  assert newrows[j][1:]==oldrows[i][1:]
  assert newcfg[j]==[oldcfg[i][0],[outside(d)for d in oldcfg[i][1]]]
  unchanged+=1
 # Every row of the two pinned Readers.Bound contracts, including exit ports.
 for ref,new in ((131,71),(224,85)):
  for k in range(14):
   oldop,oldtargets=reference_cfg[ref+k]
   assert newcfg[new+k]==[oldop,[new+d-ref for d in oldtargets]]
 # The unchanged previous dummy2 producer supplies an independent push2 block.
 for k in range(21):
  oldop,oldtargets=oldcfg[50+k]
  assert newcfg[99+k]==[oldop,[99+d-50 for d in oldtargets]]
 assert base.flat(newtree)==base.flat(oldtree)[:71]+base.flat(base.tree)[131:145]+base.flat(base.tree)[224:238]+base.flat(oldtree)[50:71]+base.flat(oldtree)[443:]
 # m is unchanged: Horn rows plus two inert constants, followed by saved top.
 m=n+2
 w.heads=lambda D,H,c,d,h:[w.Code('head',(j,D,H,c)) for j in range(n,0,-1)]+[2,2]
 w.gate=lambda c,D,H:0 if c==D or c==H else bridge if all(isinstance(x,int)for x in(c,D,H)) else w.Code('gate',(c,D,H))
 w.POP=[w.AX(0,0,0)]+[w.SHIFT]*(m+2)
 w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*m+[w.MP(0)]
 w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*(m+1)+[w.MP(0)]
 t,st,d,h,z,D,H,c,b=[w.var(x)for x in('t','st','d','h','z','D','H','c','b')]
 assert w.run(w.POP,(t,w.cons(z,st),d,h))==(t,st,0,z)
 assert w.run(w.PUSH,(t,st,d,h))==(0,w.cons(t,st),0,0)
 assert w.run(w.DISCARD,(t,st,0,0))==(0,st,0,0)
 for j in range(1,n+1):
  cmd=w.DISCARD+[w.AX(c,D,H)]+[w.SHIFT]*(j+1)+w.pops(m-j)
  assert w.run(cmd,(t,st,0,0))==(w.heads(D,H,c,0,0)[j-1],st,0,0)
 assert w.run(w.DISCARD+[w.AX(1,0,0)]+w.pops(m+1),(t,st,0,0))==(bridge,st,0,0)
 for ant in(0,1,w.var('antecedent_ge_2',True)):
  cmd=[w.SHIFT,w.SHIFT,w.MP(b),w.AX(b,0,0)]+[w.SHIFT]*(m+2)
  assert w.run(cmd,(0,w.cons(ant,w.cons(w.I(ant,b),st)),0,0))==(None if ant==1 else(b,st,0,0))
 results.append({'name':name,'source':str(newfile),'source_sha256':newhash,'old_source_sha256':oldhash,
 'metrics':s.metrics(newtree),'entire_word_and_CFG_agree':True,'unchanged_rows':unchanged,
 'Readers_Bound_exact_rows':28,'push2_exact_rows':21,'symbolic_command_identities':n+7,
 'heads':m,'pop':m+2,'push':m,'discard':m+1,'guarded_bridge_selector':'DISCARD; AX(1,0,0); POP^'+str(m+1),
 'allocation_ready':False,'allocation_obstruction':'maximum zero run8 exceeds inherited limit6'})
P=LANES/'bb196-lean-build/pa196'
report={'status':'PASS_SOURCE_READERS_AND_HORN_CONSERVATIVITY_REVIEW',
 'candidates':results,
 'prefix_semantics':{'input':'t=2; stack=[old_top]++old_stack; a=selector; d=old_d; h=old_h; l=pair(y,pair(x,tail)); scratch6=scratch7=0',
 'operations':['readH','readD','push','incT','incT'],
 'output':'t=2; stack=[2,old_top]++old_stack; a=selector; d=old_d+x; h=old_h+y; l=tail; scratch6=scratch7=0'},
 'conservativity':'Unchanged Horn rows and target-to1 bridge still compile by AX/MP alone. For the reverse implication, assign each equality atom its old Horn-derivability truth value; assign0 and2 true and1 false. Positive Horn rows are true by MP closure; the bridge is true if the old target is absent. Every source output is true; command truth invariance rules out t+h=1 halting. Thus replacing rho8 by2 preserves refutation existence without needing K/S, Peirce or any quantifier rule. This compares target derivability, not equality of all old and new theorem sets.',
 'source_references':{r:sha(P/r)for r in('M6/Source/AXMacro.lean','PA196/Source/Readers.lean','PA196/Source/AXBindings/B000.lean','PA196/Source/AXBindings/B001.lean')},
 'scope':'Independent exact source/CFG/reader and abstract command review. All original Horn rows, term codes, formula codes, bridge guard and outer driver are unchanged. No literal allocation, runtime replay, kernel theorem or internal-PA proof.'}
(HERE/'horn-rho-replacement-review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
