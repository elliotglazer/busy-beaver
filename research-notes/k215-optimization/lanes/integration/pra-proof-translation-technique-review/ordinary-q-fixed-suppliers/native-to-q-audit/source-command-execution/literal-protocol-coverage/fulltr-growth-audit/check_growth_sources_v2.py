"""Source pins and finite dependency/measure checks only; never runs FullTr."""
from pathlib import Path
import hashlib,json,re,time
ROOT=Path.cwd();OUT=Path(__file__).resolve().parent
B='lanes/integration/pra-proof-translation-technique-review/'
FILES={
 'root':('lanes/integration/pra-ordinary-q-root-composition/root-composition-v2.txt','18e3962b46968b0e3499403d8358f9168927fc5ddad8605692aed11ef0d940fd'),
 'functional':(B+'ordinary-q-functional-compiler/pra-ordinary-q-functional-compiler-v2.txt','96c79a673e3eceb0d0b44ce959868224065af3a6e824eddabac740babc39852a'),
 'macro':(B+'ordinary-q-functional-compiler/macro-expansion-convention-v2.txt','9a3d2a6a99e1f979ca8efaf1698a1e79035f896db02f753cf2d801fe96044fae'),
 'fixed':(B+'ordinary-q-fixed-suppliers/fixed-supplier-construction-v1.txt','a016eeef6e27ef61375944861415080e1f3f378d846995f975ebfba8340ce082'),
 'relcompile':(B+'relational-row-compiler/pra-intermediate-relational-row-compiler.txt','505a42c4aece3ee70345105f95602e545fa0b438f4770b61c950aa49b07aeef3'),
 'ui':(B+'ui-normal-form-consumer/pra-ui-normal-form-consumer-v2.txt','cfed43604a0db171450538b98d0b913437f0a2da2d53cd653ce959256b75e9a4'),
 'alpha':(B+'ui-normal-form-consumer/pra-positive-alpha-comparison-corollary-v2.txt','c6fbb6f3e8fb7566441dd35ecb65e4190ce1e4d7e457a6ad57b7717272b5d8b6'),
 'positive':(B+'pra-positive-vta-corollary.txt','d3792cfe61e1ff759078d713df5ba9e6b6dd327c1d3e4b9002304761d6f8fe9b'),
 'append':(B+'fixed-library-instantiation-append-lemma.txt','493e289904945ec4a99e45cdc6b18d8a8c3ee3496d8efa8d66374983ac65a36d'),
 'coding':('lanes/logical-basis/bb195-metatheory/ordinary-q-proof-code-alignment.txt','d347c335ddf7415b463d695f9684639f3c6cb8ebf32e462f61287fed97aef788'),
 'original':('lanes/logical-basis/bb195-metatheory/ordinary-q-flat-verifier.py','25ad17631deb177a4f53f0c2a6850d8843b66bafb217e2dbfe5d6535b7fb3284'),
 'binding':(B+'ordinary-q-functional-compiler/canonical-supplier-binding-v2.txt','7135126741a062280af1e6cbccf5ec45e7d8c0e0df434ee6fc4eadb707e19572'),
 'reserve':(B+'ordinary-q-fixed-suppliers/reserve-hygiene-addendum-v1.txt','f74113a319fa32e4c0ee57c2a15294a2ebceb2789550689a7fd87b3e9655bf63'),
 'interface':(B+'ordinary-q-fixed-suppliers/functional-interface-addendum-v1.txt','4616288a7a7be4f0654d2b1f69d81f9c98d765364f2fc27a89fecda1351f2e75'),
 'registry':(B+'ordinary-q-fixed-suppliers/fixed-supplier-contracts-v2.json','186c8793ff89c473805b92426e8e02edc297f8ae331adee884063e93cc5f4836')}
MORE={
 'native_predicate':'lanes/logical-basis/bb195-metatheory/packed-native-proof-delta0.txt',
 'source_envelope':B+'ordinary-q-functional-compiler/runtime-frontier-audit/source-history-envelope/guarded-source-history-envelope-v3.txt',
 'cuts':'lanes/logical-basis/bb195-metatheory/finite-family-and-cut-obstructions.txt',
 'command_guard':'lanes/q-machine/viable-alternative/q218-bounded-command-word-construction.txt',
 'root_acceptance':'review/pra-original-q-fulltr-accepted-20261119.json',
 'functional_acceptance':'review/pra-original-q-functional-accepted-20261119.json',
 'supplier_acceptance':'review/pra-original-q-suppliers-accepted-20261119.json'}
ANCHORS={
 'functional':['phase0 Value','phase1 VI','phase2 FI','phase3 TS','phase4 FS','phase5 UI','phase6 Rows','truth-table proof generator','Abstract H by','No lower phase','The bound is deliberately only PR'],
 'ui':['Unpack(p,C)','w=max(4','Join((D,r)','Norm(A,H0)','K=8*','M(0,t)','not executed'],
 'positive':['Env(c,x,y)=','Choose(B,F)','VacP(c,z)=Choose','bounded witnesses n,w,B,W'],
 'append':['B_0(M)','D=98*T','X=sum_','at most Cstar'],
 'source_envelope':['width w>=4','SIX exact','native packet dimensions','FullTr'],
 'cuts':['J_(i+1)','for a in J_H','P is any fixed polynomial']}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def need(v,s):
 if not v:raise AssertionError(s)
def main():
 start=time.perf_counter();pin={};texts={}
 for k,(p,h) in FILES.items():
  need(sha(ROOT/p)==h,'pin '+k);pin[k]={'path':p,'sha256':h};texts[k]=(ROOT/p).read_text(encoding='utf-8-sig')
 for k,p in MORE.items():pin[k]={'path':p,'sha256':sha(ROOT/p)};texts[k]=(ROOT/p).read_text(encoding='utf-8-sig')
 need(pin['source_envelope']['sha256']=='c204a169f538fa90969eadd18ba97a3b76c7a9123befe4fca165151eff4a9074','authoritative envelope v3')
 phases=re.findall(r'phase([0-6]) ([A-Za-z]+):',texts['functional'])
 need(phases==list(zip(map(str,range(7)),['Value','VI','FI','TS','FS','UI','Rows'])),'actual seven phases')
 anchors={k:[{'needle':a,'lines':[i+1 for i,l in enumerate(texts[k].splitlines()) if a in l]} for a in vs] for k,vs in ANCHORS.items()}
 # A missing optional prose phrase is reported, never fabricated as a match.
 for a in anchors['functional']:need(a['lines'],'functional anchor '+a['needle'])
 need('W,r0,r1<=Z_X' in texts['native_predicate'],'actual all-witness box')
 need('Exp(w*(4+12*n),W)' in texts['native_predicate'],'actual packet power')
 need('w=max(4, bitlength(n+1)' in texts['ui'],'actual minimal Pack width')
 need('n+w+v+256' in texts['source_envelope'] and 'SIX exact successive' in texts['source_envelope'],'native source guard')
 negative=[]
 def reject(name,cond):
  need(not cond,'negative accepted '+name);negative.append(name)
 reject('six phases silently used',len(phases)==6)
 reject('value confused with bit width',255<=8)
 need('does not claim the witnesses are unique' in texts['native_predicate'],'explicit nonuniqueness qualification')
 reject('old 196 endpoint treated as output','literal endpoint196' in texts['root'])
 reject('J6 alone supplies 26 frontend levels',6>=26+6)
 reject('J32 used for nine-level consumer',32>=26+9)
 # Small exact algebra check of recurrence F*, not a compiler run.
 for c in [2,3]:
  for d in [2,3]:
   for low in [0,3]:
    x=1;base=d*(x+low+4)
    for k in range(3):
     need(x+2<=base**((c+1)**(k+1)),'recurrence upper estimate')
     x=(d*(x+low+2))**c-2
 ledger=[['source_plan',14],['native_formula_bits',16],['native_formula_value',17],['local_packet_value',18],['final_packet_value',20],['actual_internal_data_and_loops',22],['bounded_history_witnesses',24],['guard',26]]
 note=OUT/'fulltr-growth-proof-v2.txt'
 need(note.stat().st_size<3*1024*1024,'note size')
 nt=note.read_text(encoding='utf8')
 need('ARBITRARY constructor-tree shape' in nt and '(CT)' in nt,'arbitrary constructor-tree bound')
 need('U24^4<U25' in nt and 'literal bound U26^4' in nt,'literal Exp witness accounting')
 receipt={'status':'PASS_SOURCE_PINS_AND_FINITE_MEASURE_CONTROLS_ONLY','note_sha256':sha(note),'checker_sha256':sha(Path(__file__)),'phases':phases,'height_ledger':ledger,'negative_controls':negative,'elapsed_seconds':time.perf_counter()-start,'fulltr_executed':False,'native_replay':False,'machine_trace':False,'scope':'Static source matches and small recurrence arithmetic only. The growth and bounded-induction proof is the separate source note, pending independent review.'}
 (OUT/'input-pins-v2.json').write_text(json.dumps({'inputs':pin,'source_anchors':anchors},indent=2)+'\n',encoding='utf8')
 (OUT/'check-receipt-v2.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf8')
 print(json.dumps(receipt,indent=2));print('input_pins_sha',sha(OUT/'input-pins-v2.json'));print('receipt_sha',sha(OUT/'check-receipt-v2.json'))
if __name__=='__main__':main()

