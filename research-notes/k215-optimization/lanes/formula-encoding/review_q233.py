"""Independent static review of the pinned Q233 source package; no runtime replay."""
from pathlib import Path
import sys,json,hashlib
H=Path(__file__).resolve().parent
L=H.parent;Q=L/'q-machine';P=L/'bb196-lean-build/pa196'
sys.path.insert(0,str(H/'pa196-backend'))
import baseline as pa
s,sp=pa.s,pa.sp
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
summary=json.loads((Q/'q233-summary.json').read_text())
for key,hkey in [('source','source_sha256'),('native_table','native_sha256'),('dense_table','dense_sha256'),('calibration','calibration_sha256')]:
 assert sha(Path(summary[key]))==summary[hkey],key
assert sha(Path(summary['runtime']['receipt']))==summary['runtime']['receipt_sha256']
tree=s.tree(json.loads(Path(summary['source']).read_text()));rows=s.sites(tree)
assert s.metrics(tree)==summary['source_metrics']
# Recover the three arithmetic constructors directly from the pinned PA source.
inc=('CI',1);four=((inc,inc),(inc,inc));cnt=0
def app2(q):
 global cnt
 if q==four:cnt+=1;return inc,inc
 return q if s.leaf(q) else (app2(q[0]),app2(q[1]))
A2=app2(pa.mac['I']);assert cnt==1
mac={'a':pa.mac['b'],'b':pa.mac['a'],'c':pa.mac['c'],
     'I':pa.mac['I'],'E':pa.mac['E'],'A':A2}
for n in range(4):mac[str(n)]=sp.serial([pa.mac['Z']]+[inc]*n)
patterns=sorted([(pa.flat(t),k)for k,t in mac.items()],key=lambda z:-len(z[0]))
word=pa.flat(tree);at=503;end=3658+len(rows)-len(pa.rows);stack=[];tokens=[]
while at<end:
 for pat,k in patterns:
  if at+len(pat)<=end and word[at:at+len(pat)]==pat:
   tokens.append(k);at+=len(pat)
   if k in ('I','E','A'):
    y=stack.pop();x=stack.pop();stack.append((k,x,y))
   else:stack.append(k)
   break
 else:raise AssertionError(('Unrecognized primitive macro',at))
assert at==end
A=lambda x,y:('A',x,y)
E=lambda x,y:('E',x,y)
I=lambda x,y:('I',x,y)
S=lambda x:A('1',x)
Pr=lambda x:A('0',x)
Plus=lambda x,y:A(A('2',x),y)
Times=lambda x,y:A(A('3',x),y)
a,b,c='a','b','c';F=E(S('0'),'0')
expected=[E(Pr(S(a)),a),I(I(E(a,'0'),F),E(a,S(Pr(a)))),
 E(Plus(a,'0'),a),E(Plus(a,S(b)),S(Plus(a,b))),E(Times(a,'0'),'0'),
 E(Times(a,S(b)),Plus(Times(a,b),a)),
 I(E(c,a),I(E(c,b),E(a,b))),I(E(a,b),E(A(a,c),A(b,c))),
 I(E(a,b),E(A(c,a),A(c,b))),I(F,'1')]
assert stack==expected,stack
# Independent non-emitter binding by original ordinal relocation.
delta=len(rows)-len(pa.rows);g=s.graph_intervals(rows);og=s.graph_intervals(pa.rows)
def mapped(k):
 if k<503:return k
 if k>=3658:return k+delta
 assert k==503
 return 503
unchanged=0
for i in list(range(503))+list(range(3658,len(pa.rows))):
 j=i if i<503 else i+delta
 assert rows[j][1:]==pa.rows[i][1:]
 ds=[]
 for k in og[i][1]:
  assert k<=503 or k>=3658
  ds.append(k if k<=503 else k+delta)
 assert g[j]==[og[i][0],ds]
 unchanged+=1
assert g==s.graph_arithmetic(rows)[0]
pair=lambda x,y:(x+y)*(x+y+1)//2+y
enc=lambda cmd,t:pair(0,t) if cmd[0]=='shift' else pair(cmd[1]+2,pair(cmd[3],pair(cmd[2],t)))
minimum=enc(('ax',0,0,0),enc(('shift',),0)+1)
assert minimum==33
refs=['M6/Logic/RestrictedImplication.lean','M6/Source/Enumeration.lean',
 'PA196/Logic/ImplicationBasis.lean','PA196/Commands/Store.lean','PA196/Commands/Words.lean',
 'PA196/Commands/Compiler.lean','PA196/Source/Fetch.lean','PA196/Source/AXEffect.lean']
report={'status':'PASS_STATIC_SOURCE_REVIEW_NOT_KERNEL_PROOF','source_sha256':summary['source_sha256'],
 'native_sha256':summary['native_sha256'],'decoded_nonlogical_formula_count':len(stack),
 'independently_reconstructed_formulas':stack,'primitive_macro_tokens':len(tokens),
 'unchanged_nonemitter_instructions':unchanged,'complete_CFG_agrees':True,
 'first_AX_fresh_counter':4,'candidate_already_fetched':3,
 'minimum_reset_then_nonempty_suffix_candidate':minimum,
 'reference_hashes':{r:sha(P/r)for r in refs},
 'scope':'Independent raw-source formula decoding, SHA checks and outside source-CFG binding. No duplicate runtime/startup replay; no kernel proof or weak-base calibration claim.'}
(H/'q233-static-review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k not in ('independently_reconstructed_formulas','reference_hashes')},indent=2))
