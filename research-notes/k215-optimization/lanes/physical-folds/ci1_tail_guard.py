"""Conservative placement guard for the PA196 backend's canonical CI1 entry.

The existing code-word contract prohibits seven consecutive zeroes. CI1's
register-marking pass temporarily appends a zero to the code word. Reject a
CI1 leaf with a six-zero tail. This guards the delimiter-return phase only;
it does not replace decoder, entry-action, or full symbolic-runtime checks.
"""
from pathlib import Path
import json,sys,hashlib

def ci1_return_scan_admissible(path: str, terminal_write: int | None = None) -> bool:
 """Whether CI1's temporary code word avoids the seven-zero delimiter.

 path includes the terminal source bit. None means the canonical CI1 entry
 preserves that bit. An explicit write models a different entry, whose own
 correctness must be proved separately. True certifies only this scanner
 condition; decoder/entry/runtime contracts remain required.
 """
 if not isinstance(path,str) or not path or set(path)-{'0','1'}:
  raise ValueError('path must be a nonempty binary string')
 if terminal_write is None:terminal_write=int(path[-1])
 if terminal_write not in (0,1):raise ValueError('terminal_write must be 0 or 1')
 temporary_word=path[:-1]+str(int(terminal_write))+'0'
 return '0000000' not in temporary_word

def ci1_bad_sites(rows):
 """Violations for canonical, terminal-bit-preserving CI1 entries only."""
 return [{'site':i,'path':path}for i,(path,op,arg)in enumerate(rows)
         if(op,arg)==('CI',1)and not ci1_return_scan_admissible(path)]

def main():
 assert ci1_return_scan_admissible('1000001')
 assert not ci1_return_scan_admissible('1000001',terminal_write=0)
 assert not ci1_return_scan_admissible('1000000')
 assert ci1_return_scan_admissible('1000000',terminal_write=1)
 assert ci1_return_scan_admissible('100000')
 assert not ci1_return_scan_admissible('1'+'0'*7+'1')
 P=Path(__file__).parent;sys.path.insert(0,str(P.parent/'formula-encoding/pa196-backend'))
 import baseline as pa
 table=P.parent/'emitter-sharing/unfold1305-214/candidate.native.tm'
 T=pa.b.read_table(table.read_bytes().replace(b'#! start 74\n',b'#! start 0\n',1))
 chain=[2,3,5,9,15,23,34]
 for i,q in enumerate(chain):
  assert T[q,1]==(1,-1,2)
  assert T[q,0]==(0,-1,chain[i+1]if i<6 else 75)
 assert T[75,1]==(1,1,84)
 blocks=[]
 for k in range(8):
  bits=[1]+[0]*k;q=2;head=k;used=[]
  # Every read is inside the displayed word. Thus the exterior is arbitrary.
  for step in range(k+1):
   assert 0<=head<len(bits)
   bit=bits[head];w,d,n=T[q,bit];used.append([q,bit,w,d,n]);bits[head]=w;head+=d;q=n
  assert bits==[1]+[0]*k
  assert(q,head)==((2,-1)if k<=6 else(84,1))
  blocks.append({'zeroes':k,'steps':k+1,'final_state':q,'final_head':head,'word_preserved':True,'read_exterior':False,'rows':used})
 sources=[P.parent/'formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json']+sorted((P/'plateau-layout2').glob('beam-promising-*.json'))
 audits=[]
 for source in sources:
  rows=json.loads(source.read_text());bad=ci1_bad_sites(rows)
  a={'source':str(source),'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'ci1_sites':sum((op,arg)==('CI',1)for _,op,arg in rows),'bad_sites':bad}
  if source.name.startswith('beam-promising'):
   i=int(source.stem.rsplit('-',1)[1]);r=json.loads((P/f'ci1-tail-audit/beam-{i}-full-runtime.json').read_text())
   actual=[{'site':v['site'],'path':v['path']}for v in r['failures']];assert actual==bad
   a['runtime_status']=r['status'];a['cases_checked']=r['cases_checked'];a['expected_cases']=r['expected_cases'];a['all_failures_exactly_predicted']=True
  else:assert not bad
  audits.append(a)
 report={'scope':'Exact finite all-exterior delimiter-scan identities and source placement guard. This is not a kernel certificate or a replacement for full runtime/decoder obligations.','table_sha256':hashlib.sha256(table.read_bytes()).hexdigest(),'canonical_ci1_entry':'(b, R, 61), preserving the terminal source bit b','intermediate_word':'original source path followed by one added zero, before the temporary unary gap','guard_under_existing_no_seven_zero_code_contract':'CI1 leaf path must not end in six zeroes','scanner_blocks':blocks,'source_audits':audits,'full_trace_files':['accepted-full-trace.json','failing-full-trace.json']}
 (P/'ci1-tail-audit/guard-audit.json').write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps({'scanner_blocks':len(blocks),'sources':len(audits),'ci1_sites_checked':sum(a['ci1_sites']for a in audits),'violations':sum(len(a['bad_sites'])for a in audits),'all_five_full_runtime_failure_sets_match_guard':True}))
if __name__=='__main__':main()

