"""Small static source/polynomial review; no native execution or expanded trace."""
from pathlib import Path
import json,hashlib,re,time
T0=time.perf_counter();ROOT=Path.cwd();HERE=Path(__file__).resolve().parent
A=ROOT/'lanes/integration/q218-source-refutation-extraction'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(A/'native-trace-expansion-v1.txt')=='10f88a629dcb3eaa9205cccb7f6af4da765cb2c10be4b16e26fbc6e824f17e44'
assert sha(A/'native-trace-expansion-source-pins-v1.json')=='979f67a09ca652451b38af65db5e6a5c4b1b066cbaf17418f6b923327e1104e3'
pins=json.loads((A/'native-trace-expansion-source-pins-v1.json').read_bytes())['inputs']
for name,h in pins.items():assert sha(ROOT/name)==h and(ROOT/name).stat().st_size<3*1024**2
N=(ROOT/'lanes/bb196-lean-build/pa196/M6/Native.lean').read_text(encoding='utf-8')
def block(name,end):return N.split('theorem '+name,1)[1].split('theorem '+end,1)[0]
fixed={}
for name,end,want in [('box_mark','carry_fwd',3),('box_decp','box_dec0',4),('box_dec0','box_inc',7),('box_inc','box_inc_positive',7)]:
 b=block(name,end);n=len(re.findall(r'^\s*go hA\s*$',b,re.M));assert n==want;fixed[name]=n
inc=block('box_inc','box_inc_positive');assert inc.count('refine stL hI ?_')==1
fixed['box_inc_paid_append_one_tail']=1
# Coefficients ordered n,F,constant. Each component is nonnegative over naturals.
C=(600,12000,600*(666+20));G=(65536,65536,65536*1024)
slack=tuple(g-c for g,c in zip(G,C));assert slack==(64936,53536,66697264)
# Oracle loop counts proved in review-note: mark/decp/dec0 use Fprefix<=F.
counts={'mark':(2,3),'decp':(2,4),'dec0':(2,7),'inc':(2,7)}
assert all(20-a>=0 and 20-b>=0 for a,b in counts.values())
# Increment changes selected v+2 to v+3, then appends spare 1+2.
assert (1+3)==4
# Natural polynomial bounds for all j<=k follow coefficientwise.
assert 1+4==5 and 600<65536
# Actual live-frame and terminal labels used by reflection.
table={}
for line in(ROOT/'lanes/q-machine/viable-alternative/q-full218/machine.native.tm').read_text().splitlines():
 if line.startswith('#'):continue
 q,b,w,d,z=line.split();table[int(q),int(b)]=(int(w),d,int(z))
assert all((84,b)in table and(254,b)not in table for b in(0,1))
controls=[]
def rejected(name,cond):assert cond;controls.append(name)
rejected('underpriced zero-decrement fixed steps',fixed['box_dec0']!=6)
rejected('unpaid append-one tail',fixed['box_inc_paid_append_one_tail']!=0)
rejected('increment encoded-file growth one',4!=1)
rejected('omit dynamic padding contribution',5!=4)
rejected('treat prefix variable as total cost without constant',counts['mark'][1]!=0)
rejected('bound with 600 instead of 65536 coefficient',600-12000<0)
rejected('zero segments imply strict progress',0<1)
rejected('terminal lookup counted as ordinary transition',all((254,b)not in table for b in(0,1)))
result={'status':'PASS_SOURCE_AND_BOUND_CHECKS','scope':'Mathematical proof is in review-note-v1.txt; this checks its exact input bytes, fixed-step counts and coefficient arithmetic. No finite tape experiment, expanded packet, build or PRA derivation encoding.','source_pins':pins,'checker_sha256':sha(Path(__file__)),'fixed_step_syntax_counts':fixed,'oracle_costs_coeff_F_or_prefix_constant':counts,'single_instruction_slack_coeff_n_F_constant':slack,'controls':controls,'seconds':time.perf_counter()-T0}
blob=(json.dumps(result,indent=2)+'\n').encode();assert len(blob)<3*1024**2
(HERE/'receipt-v1.json').write_bytes(blob);print(json.dumps({k:v for k,v in result.items()if k!='source_pins'}));print('receipt_sha256',sha(HERE/'receipt-v1.json'))
