"""Check a dependency-minimized equation-rule compiler example numerically."""
from pathlib import Path
import json,hashlib,time
import pra_iter_horn12 as h
P=Path(__file__).parent;start=time.monotonic();path=P/'pra12-goodstein-parameter.json';c=json.loads(path.read_text())
assert c['premises']==[];claim=c['conclusions']['source_line_10'];needed=set();todo=[claim['line']]
while todo:
    i=todo.pop()
    if i in needed:continue
    needed.add(i);row=c['proof'][i]
    if row[0]=='MP':todo.extend(row[1:])
    else:assert row[0]=='AX'
node_needed={claim['formula']}
for i in needed:
    row=c['proof'][i]
    if row[0]=='AX':node_needed.update(row[2:])
todo=list(node_needed)
while todo:
    i=todo.pop();op,*args=c['nodes'][i]
    if op in('C','P','It','E','Imp'):
        for j in args:
            if j not in node_needed:node_needed.add(j);todo.append(j)
    else:assert op in('Z','S','L','R'),'no schematic parameter may remain in this concrete example'
nums={};totalbits=0;const={'Z':h.Z,'S':h.S,'L':h.L,'R':h.R}
for i in sorted(node_needed):
    op,*args=c['nodes'][i]
    value=const[op]if op in const else {'C':h.C,'P':h.P,'It':h.Rec,'E':h.E,'Imp':h.Imp}[op](*(nums[j]for j in args))
    assert value.bit_length()<1000000
    totalbits+=value.bit_length();assert totalbits<64000000
    nums[i]=value
mapping={};steps=[]
for i in sorted(needed):
    row=c['proof'][i]
    new=[0,row[1],*(nums[j]for j in row[2:])]if row[0]=='AX'else[1,mapping[row[1]],mapping[row[2]]]
    mapping[i]=len(steps);steps.append(new)
assert h.check_steps(steps)==nums[claim['formula']]
bad=[row[:]for row in steps];bad[-1]=[1,len(steps)-1,0];assert h.check_steps(bad)is None
rowcodes=[h.seq(row)for row in steps];framing_budget=sum(2*x.bit_length()+1 for x in rowcodes)
code=None
if framing_budget<16000000:
    code=h.seq(rowcodes);assert h.check_code(code)==nums[claim['formula']]
assert any(row[0]=='AX' and row[1]==11 for i in needed for row in [c['proof'][i]])
result={'status':'PASS_PRODUCTION_STEPS_SEQUENCE_CHECKED' if code is not None else 'PASS_PRODUCTION_STEPS_SEQUENCE_SKIPPED_SIZE_CAP','endpoint':'source_line_10','source_example':'count(n,p)=n proved by Goodstein induction with actual base and step proofs','retained_proof_rows':len(steps),'retained_term_formula_nodes':len(nums),'maximum_numeric_node_bits':max(x.bit_length()for x in nums.values()),'total_numeric_node_bits':totalbits,'framed_proof_bits':None if code is None else code.bit_length(),'framed_proof_upper_bits':framing_budget,'sequence_bit_cap':16000000,'encoded_sequence_checked':code is not None,'iteration_uniqueness_used_in_slice':True,'invalid_reference_rejected':True,'expanded_numeric_proof_saved':False,'certificate_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'seconds':time.monotonic()-start,'scope':'Concrete source-induction proof passes production check_steps. check_code runs only below the reported sequence size cap. First-order translation and formal kernel composition remain separate.'}
(P/'pra12-goodstein-parameter-numeric-check.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
