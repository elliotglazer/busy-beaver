"""Finite table/encoding checks only. No TM run or long trace is executed."""
from pathlib import Path
import argparse, hashlib, json, math, re, time

HERE=Path(__file__).resolve().parent
ROOT=next(p for p in HERE.parents if (p/'AGENTS.md').is_file())
V='lanes/q-machine/viable-alternative/'
M='lanes/bb196-lean-build/pa196/'
F=M+'vendor/Foundation/Foundation/FirstOrder/Arithmetic/'
PINS={
 V+'q-full218/machine.native.tm':'c9f62f6f88158b5c64a40d0b699f9313e19ea14a9c81e6a85f74502088970b8f',
 V+'q-full218/machine.tm':'d147363c8afd6bcc352777c1ed3a76bfc2f02826120215e9a3c4d5311164302b',
 'lanes/champion-lean-build/project/Q218/Table.lean':'a00853be8cac15f4cabeec614c90794a22e0b0519ea0537d1f68604baa421824',
 M+'M6/Zip.lean':'45117844aa6d25ab92b05276a80d2931ea28a75c9ab98f0bd9e5b12b1683050a',
 M+'PA196/Arithmetic/Machine/Exact/PAStepFormula.lean':'2f150e92350582fdb8d0fe61885950beb85f667aca9d34a639dad7ca96b816c8',
 M+'PA196/Arithmetic/Machine/Exact/PAHaltingFormula.lean':'3da08f49ee427e36a93d036be2cf7e9cf22d892a588af7dd957089f564d9c8d4',
 F+'HFS/Vec.lean':'e089bad01950e3f7217bc46cb77f7ca64765e5dd2077d30b723d2a8feb3450c4',
 F+'HFS/Basic.lean':'02d035956736f44d9f38a766310336229891678ffeaea6bfafdb45473b05ed64',
 F+'HFS/Fixpoint.lean':'2757f3e17a0822181945d73f11d8951ca73fddd16fbd890364e3fa8600f1f9a9',
 F+'HFS/PRF.lean':'cd221db743cd073ecb0640fbb32ab4b0b9f02c6420391c67ec634edd0ab0ff97',
}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def need(ok,label):
 if not ok:raise AssertionError(label)
def table(path):
 out={}
 for line in path.read_text().splitlines():
  if line.startswith('#') or not line.strip():continue
  parts=line.split();need(len(parts)==5,'row arity')
  q,b,w,d,n=parts;q,b,w,n=map(int,(q,b,w,n))
  need(q>=0 and n>=0 and b in (0,1) and w in (0,1) and d in ('L','R'),'literal row domain')
  need((q,b) not in out,'duplicate row');out[q,b]=(w,d,n)
 return out

def parse_lean_machine(text):
 body=text.split('def machine : TMN := fun q read =>',1)[1].split('/--',1)[0].strip()
 toks=re.findall(r'if|then|else|q|read|none|some|true|false|\d+|[<=(,)]',body)
 need(re.sub(r'\s+','',body)==''.join(toks),'no ignored machine syntax')
 i=0;constants=[]
 def take(x=None):
  nonlocal i
  v=toks[i];i+=1
  if x is not None:need(v==x,'machine syntax '+x)
  return v
 def expr():
  t=take()
  if t=='none':return ('none',)
  if t=='some':
   take('(');w=take();take(',');d=take();take(',');q=int(take());take(')')
   need(w in ('true','false') and d in ('true','false'),'bool row')
   return ('some',int(w=='true'),'R' if d=='true' else 'L',q)
  need(t=='if','conditional machine')
  cond=take()
  if cond=='q':
   cmp=take();need(cmp in ('<','='),'comparison');n=int(take());constants.append(n);test=(cmp,n)
  else:need(cond=='read','read test');test=('read',)
  take('then');yes=expr();take('else');no=expr();return ('if',test,yes,no)
 tree=expr();need(i==len(toks),'complete machine syntax')
 def evaluate(q,b,node=tree):
  if node[0]=='none':return None
  if node[0]=='some':return node[1:]
  t=node[1];v=bool(b) if t[0]=='read' else q<t[1] if t[0]=='<' else q==t[1]
  return evaluate(q,b,node[2] if v else node[3])
 return evaluate,max(constants),len(toks)

def verify_map(N,D,mp):
 S={q for q,b in N}
 need(len(S)==218 and len(N)==436 and len(D)==436,'table sizes')
 need(set(D)=={(q,b) for q in range(218) for b in (0,1)},'dense working domain')
 need(set(N)=={(q,b) for q in S for b in (0,1)},'native complete rows')
 need(254 not in S and set(mp)==S|{254},'native map domain')
 need(set(mp.values())==set(range(219)) and len(mp)==219,'bijection')
 need(mp[74]==0 and mp[254]==218,'start and halt labels')
 for (q,b),(w,d,r) in N.items():
  need(r in mp,'closed native targets')
  need(D[mp[q],b]==(w,d,mp[r]),'exact conjugate row')
 seen={74};todo=[74]
 while todo:
  q=todo.pop()
  for b in (0,1):
   r=N[q,b][2]
   if r!=254 and r not in seen:seen.add(r);todo.append(r)
 need(seen==S,'rooted graph domain')
 return S

def square(a,b):return b*b+a if a<b else a*a+a+b
def unpair(n):
 s=math.isqrt(n);d=n-s*s
 return (d,s) if d<s else (s,d-s)
def vector(xs):
 out=0
 for x in reversed(xs):out=square(x,out)+1
 return out
def nth(v,i):
 for _ in range(i):v=unpair(max(v-1,0))[1]
 return unpair(max(v-1,0))[0]
def bits(xs):
 return sum(int(b)<<i for i,b in enumerate(xs))

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--write',action='store_true');args=ap.parse_args()
 start=time.monotonic()
 for p,h in PINS.items():need(sha(ROOT/p)==h,'pin '+p)
 N=table(ROOT/(V+'q-full218/machine.native.tm'));D=table(ROOT/(V+'q-full218/machine.tm'))
 order=[74]+sorted({q for q,b in N}-{74});mp={q:i for i,q in enumerate(order)};mp[254]=218
 S=verify_map(N,D,mp)
 lean=(ROOT/'lanes/champion-lean-build/project/Q218/Table.lean').read_text()
 eval_lean,largest,tokens=parse_lean_machine(lean)
 need(tokens<50000,'syntax size')
 for q in range(largest+2):
  for b in (0,1):need(eval_lean(q,b)==N.get((q,b)),'actual Lean machine row')
 # For every q above the largest comparison constant, all tests have the
 # same truth values as at largest+1, so the finite check covers all Nat q.
 declared=json.loads('['+lean.split('def workingLabels : List Nat := [',1)[1].split(']',1)[0]+']')
 need(declared==order,'literal Lean working label order')
 for name,value in [('start',74),('root',84),('halt',254)]:
  need(f'def {name} : Nat := {value}' in lean,'literal control constant')
 negatives=[]
 def reject(label,f):
  try:f()
  except AssertionError:negatives.append(label);return
  raise AssertionError('negative accepted '+label)
 wrong=dict(mp);wrong[74],wrong[84]=wrong[84],wrong[74]
 reject('root84 substituted for blank74',lambda:verify_map(N,D,wrong))
 wrong=dict(mp);wrong[254]=217
 reject('terminal state mapped to working state',lambda:verify_map(N,D,wrong))
 bad=dict(D);row=bad[0,0];bad[0,0]=(1-row[0],row[1],row[2])
 reject('changed write bit',lambda:verify_map(N,bad,mp))
 bad=dict(D);row=bad[0,0];bad[0,0]=(row[0],'L' if row[1]=='R' else 'R',row[2])
 reject('changed move direction',lambda:verify_map(N,bad,mp))
 bad=dict(D);row=bad[0,0];bad[0,0]=(row[0],row[1],(row[2]+1)%219)
 reject('changed successor',lambda:verify_map(N,bad,mp))
 bad=dict(D);bad[218,0]=(0,'R',218)
 reject('post-halt outgoing row',lambda:verify_map(N,bad,mp))
 need(7 not in S and 254 not in S,'invalid native-label control')
 # Small static code examples, never an actual TM history.
 need(square(1,2)==5 and (1+2)*(1+2+1)//2+2==8,'distinct pair conventions')
 for xs in ([0],[0,218],[0,1,2],[1,0,1],[0,0,0]):
  v=vector(xs)
  need([nth(v,i) for i in range(len(xs))]==list(xs),'exact vector order')
  need(nth(v,len(xs))==0,'zero default tail')
 reject('Cantor vector substituted',lambda:need(nth(9,0)==1,'wrong square decode'))
 reject('reversed chronological vector',lambda:need(nth(vector([218,0]),0)==0,'order'))
 reject('old terminal196 retained',lambda:need(nth(vector([0,218]),1)==196,'terminal'))
 reject('extra halt-check configuration',lambda:need(218<218,'no step from terminal'))
 need(bits([1,0,1,0,0])==bits([1,0,1])==5,'trailing-zero quotient')
 need(bits([1,0])!=bits([0,1]),'least-significant head convention')
 # A symbolic source row instance checks the two transfer formulas. It is
 # not connected to any actual machine run or table reachability claim.
 l,t,w,e=1,2,1,0
 need(2*(2*t+w)+e==10 and 2*l+w==3,'left/right stack equations')
 reject('left-move head/write swapped',lambda:need(2*(2*t+e)+w==2*(2*t+w)+e,'head/write order'))
 extra=[M+'PA196/Arithmetic/Machine/Exact/PANatTape.lean',
 M+'PA196/Arithmetic/Machine/Exact/PAStepSemantics.lean',
 M+'PA196/Arithmetic/Machine/Exact/EndpointTraceAdequacy.lean',
 M+'PA196/Arithmetic/Machine/EndpointZipNatTape.lean',F+'IOpen/Basic.lean',
 V+'package_full_q218.py',V+'crosscheck_q218.py',V+'q-full218/artifact.json',
 'lanes/logical-basis/full-q-trace/growth-audit.txt',
 'lanes/logical-basis/q195-halt-encoding/inverse-nth-audit.txt']
 inputs=dict(PINS)
 for p in extra:inputs[p]=sha(ROOT/p)
 manifest={'native_to_dense':[[q,mp[q]] for q in order]+[[254,218]],
  'native_blank':74,'dense_blank':0,'native_engine_root':84,'dense_engine_root':mp[84],
  'native_terminal':254,'dense_terminal':218,'dense_rows':[[q,b,*D[q,b]] for q in range(218) for b in (0,1)],
  'trace_convention':'Same square-pair Vec/nthDef and rowFormula schema as pinned exact PA196 source; instantiate these 436 rows and terminal218 only. No new Lean declaration.',
  'initial':[0,0,0],'terminal':218,'trace_indices':'0..n inclusive; row checks i<n; n positive for blank halt'}
 receipt={'status':'PASS_TABLE_CONJUGACY_AND_ENCODING_CONTROLS','inputs':inputs,
  'checker_sha256':sha(Path(__file__)),'working_states':218,'rows_checked':436,
  'lean_table_largest_test':largest,'lean_table_tokens':tokens,
  'dense_engine_root':mp[84],'negative_controls':negatives,'elapsed_seconds':time.monotonic()-start,
  'machine_execution':False,'trace_generation':False,
  'scope':'All finite table rows checked, with all-natural Lean function agreement by comparison partition. Small code controls only; general run/trace proof is separate source note.'}
 if args.write:
  for name,obj in [('binding.json',manifest),('check-receipt.json',receipt)]:
   out=HERE/name;out.write_text(json.dumps(obj,indent=2)+'\n');print(name,sha(out),out.stat().st_size)
 print(json.dumps({k:v for k,v in receipt.items() if k!='inputs'}))

if __name__=='__main__':main()
