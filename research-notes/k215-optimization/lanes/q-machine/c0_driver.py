"""Read-only extraction of published C0 register helpers and driver."""
from pathlib import Path
import ast,json
import q_emitter as q
s=q.s
D=Path(__file__).parent/'c0-reference'
target=D/'research/admission198/reconstructed_source.sites.json'
base=s.tree(json.loads(target.read_text()))
module=ast.parse((D/'research/ground_agent/proof_dependencies/target211_correctness/source/check_source_contracts.py').read_text())
expected=next(ast.literal_eval(n.value) for n in ast.walk(module) if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='expected' for t in n.targets))
NAMES=['nextproof','topwff','wffstack','axiomcode','param1','param2','scratch1','scratch2','prooflist']
def helper(k):
 if isinstance(k,int):return tuple(helper(v) for v in expected[k])
 if k=='halt':return ('CH',None)
 if k.startswith('_'):
  op,n=k.split('.');return ('CB' if op=='_break' else 'CC',int(n))
 _,name,op=k.split('.');return ('CI' if op=='inc' else 'CD',NAMES.index(name))
def reassoc(t):
 if t==((('CI',1),('CI',1)),('CC',2)):return (('CI',1),(('CI',1),('CC',3)))
 return t if s.leaf(t) else tuple(reassoc(z) for z in t)
def flat(t):return (t,) if s.leaf(t) else flat(t[0])+flat(t[1])
mac={name:reassoc(helper(k)) for name,k in [('a',166),('b',121),('c',168),('Z',171),('1',177),('I',119),('E',182),('A',182),('H',156),('readA',175),('readB',176)]}
# H is the offset-only increment block, not a complete binary operation.
mac['+']=('CI',1)
# Exact final-C0 helpers. These account for its later source reassociations.
def get(lo,hi):return q.sp.serial(q.sp.closed_forest(base,lo,hi))
mac={k:get(lo,hi) for k,lo,hi in [('a',81,107),('b',274,300),('c',55,81),('Z',55,74),('I',121,146),('readB',41,55),('readA',107,121)]}
mac['+']=('CI',1)
if __name__=='__main__':
 word=flat(base);pats=sorted([(flat(v),k) for k,v in mac.items()],key=lambda z:-len(z[0]))
 at=41;hi=3037;out=[]
 while at<hi:
  for seq,k in pats:
   if word[at:at+len(seq)]==seq:
    out.append([k,at,at+len(seq)]);at+=len(seq);break
  else:raise AssertionError((at,word[at:at+10]))
 print(json.dumps(out,separators=(',',':')))

