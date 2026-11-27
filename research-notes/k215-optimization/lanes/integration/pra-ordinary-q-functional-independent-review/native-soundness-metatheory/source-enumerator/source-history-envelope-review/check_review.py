"""Independent finite source/codec checks. No source or TM execution.

These diagnostics support the separate conventional source review; they are not
a formal proof. Producer Python is neither imported nor executed.
"""
from pathlib import Path
from bisect import bisect_left
import copy, hashlib, json, sys, time

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / 'AGENTS.md').exists())
BASE = 'lanes/integration/pra-proof-translation-technique-review/ordinary-q-functional-compiler/runtime-frontier-audit/source-history-envelope/'
Q = 'lanes/q-machine/viable-alternative/'
M = 'lanes/bb196-lean-build/pa196/M6/Source/'
F = 'lanes/bb196-lean-build/pa196/vendor/Foundation/Foundation/FirstOrder/Arithmetic/Exponential/'
PIN = {
 BASE+'guarded-source-history-envelope-v3.txt':'c204a169f538fa90969eadd18ba97a3b76c7a9123befe4fca165151eff4a9074',
 BASE+'source-note-v2-v3.diff':'0d3debdac977a503d3d97f102c54ccdb9d69ce5f4233076791f0fa7330cab907',
 BASE+'check_envelope_sources_v3.py':'26ec8467bdee414b223793fc6f5f74fd1717b4fcb1bae432c813a3173f5619d2',
 BASE+'source-envelope-check-v3.json':'f7c0b6e1092294ee6e21bac88930f39252496ee0ad0d3238d3afa890fbea64ad',
 BASE+'guarded-source-history-envelope-v2.txt':'01da2268983dcd840b4e0462238d7d6391a68cdc23cfba927b66750d8744349b',
 BASE+'handoff-v2.json':'ea015a712fe973cee19c5a193b33d8bccb9c0d60fbbb5390b3eedd70d4652c2d',
 BASE+'attempts-v1.json':'bddb44204bb3fc649728b3aaf1f90664b530bf7e255cbe5db25677d60364facf',
 BASE+'source-note-v1-v2.diff':'705c1e67390e037a3d28a7ee66fb7eb326cdb00083b902991ed254b396fdae5b',
 Q+'q-full218/source.sites.json':'70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd',
 Q+'q218-bounded-persistent-enumeration.txt':'9a84d27d985f30ba030b8b57de47a54c810103c4d941f74e5b770036b0e31af3',
 Q+'q218-bounded-command-word-construction.txt':'531c03138095545e2e02564af7d0d2d236b6edf211c446a3b25ac967521df990',
 Q+'q218-bounded-word-execution.txt':'72152fe5112be5b6d47cbcf3bc2606978bd231d5d56ff1530ef9feb288350881',
 M+'Syntax.lean':'92e8a61c3e8af4f4fff888254134ed795c28649d839f6fd8b9088c664b0e547f',
 M+'Semantics.lean':'8a3b455bd44831ce4f593dd32345dd53b17b8471bac13631b259e637faa88ce2',
 F+'Exp.lean':'15be91e6592911e9225c3b28086a99475881b57638da51506d651df32bce4263',
 F+'PPow2.lean':'230264a84fa4b41f76d5dd4661b1f8e7ce3aacd7dc6bb4ba4cd4dff8d59b0c5d',
 F+'Pow2.lean':'d34eb5e9847aa50a6eb708ca6757d762a865167fa91ea19a2d9f9cf5b11a8f13',
 'lanes/logical-basis/bb195-metatheory/bounded-scan-existence-from-omega1.txt':'23b439c95be1ce06e9a3d0fe41af0e67d40e13758c8e6705901f3ce504165c79',
 'lanes/logical-basis/bb195-metatheory/packed-native-proof-delta0.txt':'efefdfc15af708b96571ddbfdeebd25156898b135125bd2efb17aae2f5180b98',
 'lanes/logical-basis/bb195-metatheory/finite-family-and-cut-obstructions.txt':'00c6625e81472d6d88b96c56bfb7573a13a1680897f56573f9dd458769ca1e97',
 'lanes/integration/pra-ordinary-q-functional-independent-review/native-soundness-metatheory/source-enumerator/site50-persistent-enumerator-v2.txt':'4a2d2c0dcf64b5ee62d71351f4577f0385be7dc5b772e40c6a7754c2a52776f2',
 'lanes/integration/pra-proof-translation-technique-review/ordinary-q-fixed-suppliers/native-to-q-audit/source-command-execution/source-command-execution-proof-v1.txt':'8255dbadd481c8bafc21ccc3682b5d0e5eadea59d21c871422de7c4c2a22d7e2',
}

def sha(data): return hashlib.sha256(data).hexdigest()
def need(ok, label):
 if not ok: raise AssertionError(label)

def resolve(sites):
 """Ordered path interval lookup, separate from the producer's trie walk."""
 paths=[s[0] for s in sites]
 need(paths==sorted(paths) and len(set(paths))==len(paths),'ordered unique paths')
 for i,p in enumerate(paths):
  need(p and set(p)<={'0','1'},'binary path')
  if i+1<len(paths):need(not paths[i+1].startswith(p),'prefix-free leaves')
 def locate(p):
  k=bisect_left(paths,p)
  if k<len(paths) and paths[k].startswith(p):return k
  if k and p.startswith(paths[k-1]) and set(p[len(paths[k-1]):])<={'0'}:return k-1
  raise AssertionError('unresolved path')
 def after(p):
  k=p.rfind('0')
  return None if k<0 else locate(p[:k]+'1'+'0'*(len(p)-k-1))
 def cut(p,b,n):
  if n==0:return p
  indices=[i for i,c in enumerate(p) if c==b]
  need(0<n<=len(indices),'legal cut');return p[:indices[-n]]
 table=[]
 for p,op,a in sites:
  if op in ('CI','CD'):need(type(a)==int and 0<=a<9,'register range')
  if op=='CI':r=['inc',a,after(p)]
  elif op=='CD':r=['dec',a,after(cut(p,'0',1)),after(p)]
  elif op=='CC':r=['jump',locate(cut(p,'1',a))]
  elif op=='CB':r=['jump',after(cut(p,'0',a))]
  else:need(op=='CH' and a is None,'literal halt');r=['halt']
  table.append(r)
 return table

def fingerprint(t):return sha(json.dumps(t,separators=(',',':')).encode())
TABLE_PIN='bd8e27b0e5d896bc055bed54ce2badf896dec1e195ff7fa9664ba58677bdd729'

def pack(fields,s):
 d=1<<s;value=0;pos=1
 for x in fields:
  need(0<=x<d,'field fits radix');value+=pos*x;pos*=d
 return value,pos

def unpack(p,s,n):return [(p>>(s*j))% (1<<s) for j in range(n)]

def packet_fields(p,s,m):
 """Syntax/layout validation only, not the actual Next218 transition test."""
 d=1<<s;n=2+10*(m+1)
 need(0<=m<d and s<d and 0<=p<1<<(s*n),'packet cap')
 f=unpack(p,s,n);need(f[:2]==[m,s],'exact headers')
 rows=[f[2+10*j:12+10*j] for j in range(m+1)]
 need(rows[0]==[53,4,0,0,0,0,0,0,0,0],'exact initial record')
 need(rows[-1][0]==0,'halted terminal')
 need(all(3<=r[0]<=4704 for r in rows[:-1]),'first halt and valid-prefix controls')
 return rows

def main():
 wall=time.perf_counter();cpu=time.process_time();pins={}
 for path,pin in PIN.items():
  b=(ROOT/path).read_bytes();need(len(b)<3*1024*1024,'artifact cap')
  need(sha(b)==pin,'pin '+path);pins[path]={'sha256':pin,'bytes':len(b)}
 raw=(ROOT/(F+'Exp.lean')).read_bytes()
 need(sha(raw.replace(b'\r\n',b'\n'))=='16b0e560464126d33d6a140fa2853c27834e281885e4b5bb97db1f42528a6082','normalized Exp')
 exp=raw.decode('utf8')
 need('∃ X <⁺ y⁴, ∃ Y <⁺ y⁴' in exp,'literal internal Exp fourth powers')
 need(exp.index('lemma add_mul')<exp.index('end ISigma0')<exp.index('lemma range_exists'),'conditional lemma scope')
 sites=json.loads((ROOT/(Q+'q-full218/source.sites.json')).read_text())
 table=resolve(sites);need(len(table)==4702 and fingerprint(table)==TABLE_PIN,'whole table')
 need([i for i,r in enumerate(table) if r==['halt']]==[10],'unique halt site')
 need(table[48]==['dec',3,4690,49] and table[49]==['dec',3,4583,50],'dispatch')
 need(table[4689]==['jump',25] and table[4701]==['jump',0],'return ports')
 need([0,1,2]+[j+3 for j in range(4702)]==list(range(4705)),'disjoint control tags')

 controls=[]
 def rejects(name,fn):
  try:fn()
  except (AssertionError,KeyError,IndexError,ValueError):controls.append(name);return
  raise AssertionError('negative accepted: '+name)
 mutated=copy.deepcopy(sites);mutated[48][2]=2
 rejects('changed dispatch register',lambda:need(fingerprint(resolve(mutated))==TABLE_PIN,'table'))
 mutated2=copy.deepcopy(sites);mutated2[10][1:]=['CI',0]
 rejects('deleted sole halt',lambda:need(fingerprint(resolve(mutated2))==TABLE_PIN,'table'))
 rejects('colliding at/control tags',lambda:need(len({0,1,2}|{j+2 for j in range(4702)})==4705,'injection'))

 # Tiny artificial field lists test ONLY codec and append arithmetic.
 # They are intentionally not asserted to be source execution histories.
 rows=[[53,4,0,0,0,0,0,0,0,0],[13,7,6,5,4,3,2,1,0,9],[0,7,6,5,4,3,2,1,0,9]]
 fields=[2,13]+sum(rows,[]);p,e=pack(fields,13)
 need(packet_fields(p,13,2)==rows,'synthetic layout round trip')
 rejects('wrong width header',lambda:packet_fields(p,12,2))
 for name,index,value in [('wrong start',2,3),('exited prefix',12,1),('malformed prefix',12,2),('out of range prefix',12,4705),('early halt',12,0),('terminal exited',22,1),('terminal halt instruction instead of halted',22,13)]:
  a=fields[:];a[index]=value;v,_=pack(a,13)
  rejects(name,lambda v=v:packet_fields(v,13,2))
 rejects('unaccounted high tail',lambda:packet_fields(p+e,13,2))
 rejects('field equals radix',lambda:pack([8],3))
 append_cases=0
 for s in (1,2,3):
  d=1<<s
  for n in range(4):
   old=[(2*j+1)%d for j in range(n)];y,pos=pack(old,s)
   for x in range(d):
    yy=y+x*pos;need(yy<pos*d,'append bound')
    need(unpack(yy,s,n+1)==old+[x],'append digit preservation');append_cases+=1

 # Symbolic coefficient certificates, no input-dependent power towers.
 need(4*4702==18808,'fixed iteration exponent')
 need(800<=2**13 and 4702<2**13 and 2700<=2**12,'small coefficient absorption')
 need(5+14<2**8,'C slack (stronger finite inequality)')
 need(256**3>=18817,'V at least 2C')
 need(256**4>=3*256**3+1,'guard exponent domination base')
 need(2**6>3*3+7,'fourth-power slack base')
 # 4(3z+7) - (3(z+1)+7) = 9z+18 > 0.
 need(4*3-3==9 and 4*7-3-7==18,'fourth-power slack successor')
 need(4*24<128 and 128==2**7,'4e* exponent coefficient')
 need(2**32>32**4,'resource extraction fourth-power base')
 # For z>=32: 4z^3+6z^2+4z+1 <= 4z^3+11z^2 <= 15z^3 < z^4.
 need(4+6+4+1==15 and 15<32,'resource fourth-power successor')
 rejects('insufficient C exponent',lambda:need(5+14<2**2,'C coefficient'))
 rejects('lost fixed-iteration factor',lambda:need(4*4701==18808,'4702 iterations'))
 rejects('unpaid internal Exp fourth powers',lambda:need(8**4<=8,'E* alone cannot bound expansion'))

 result={'status':'finite source and arithmetic diagnostics passed; mathematical verdict is separate',
  'pins':pins,'resolved_sites':len(table),'resolved_table_sha256':fingerprint(table),
  'negative_controls':controls,'synthetic_append_cases':append_cases,
  'source_steps_executed':0,'TM_steps_executed':0,'producer_code_imports':0,
  'numeric_towers_expanded':0,'builds':0,
  'scope':'Synthetic codec tests do not claim any source run. Coefficient checks do not replace universal bounded induction.',
  'elapsed_seconds':time.perf_counter()-wall,'process_seconds':time.process_time()-cpu}
 need(result['process_seconds']<25,'process cap')
 out=HERE/'independent-check.json'
 if '--record' in sys.argv:
  with out.open('x',encoding='utf8',newline='\n') as f:json.dump(result,f,indent=2);f.write('\n')
 else:
  saved=json.loads(out.read_text());a=dict(result)
  for k in ['elapsed_seconds','process_seconds']:saved.pop(k);a.pop(k)
  need(saved==a,'stable saved receipt')
 print(json.dumps({'pass':True,'controls':len(controls),'append_cases':append_cases,'process_seconds':result['process_seconds'],'receipt_sha256':sha(out.read_bytes())}))

if __name__=='__main__':main()
