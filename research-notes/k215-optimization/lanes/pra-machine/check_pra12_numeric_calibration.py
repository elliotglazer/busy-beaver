"""Instantiate the unconditional recursion certificate in the production numeric checker."""
from pathlib import Path
import json,time,hashlib
import pra_iter_horn12 as h
P=Path(__file__).parent;started=time.monotonic()
c=json.loads((P/'pra12-recursion-calibration.json').read_text());assert not c['premises']
nums=[];env={'g':h.Z,'h':h.S};constants={'Z':h.Z,'S':h.S,'L':h.L,'R':h.R}
for op,*args in c['nodes']:
    if op in constants:n=constants[op]
    elif op=='parameter':n=env[args[0]]
    else:n={'C':h.C,'P':h.P,'It':h.Rec,'E':h.E,'Imp':h.Imp}[op](*(nums[j]for j in args))
    assert n.bit_length()<1000000
    nums.append(n)
steps=[]
for row in c['proof']:
    assert row[0]in('AX','MP')
    steps.append([0,row[1],*(nums[j]for j in row[2:])]if row[0]=='AX'else[1,*row[1:]])
values=h.check_steps(steps,history=True);assert values is not None
for name,claim in c['conclusions'].items():assert values[claim['line']]==nums[claim['formula']]
rowcodes=[h.seq(row)for row in steps];budget=sum(2*x.bit_length()+1 for x in rowcodes)
assert budget<4000000,('framing bound',budget)
code=h.seq(rowcodes);assert h.check_code(code)==values[-1]
bad=[row[:]for row in steps];bad[-1]=[1,len(steps)-1,0];assert h.check_steps(bad)is None
out={'status':'PASS_PRODUCTION_NUMERIC_PROOF','symbolic_certificate_sha256':hashlib.sha256((P/'pra12-recursion-calibration.json').read_bytes()).hexdigest(),'instance':env,'proof_rows':len(steps),'maximum_numeric_node_bits':max(x.bit_length()for x in nums),'framed_proof_bits':code.bit_length(),'all_five_endpoints_match':True,'invalid_reference_rejected':True,'giant_numeric_artifact_written':False,'seconds':time.monotonic()-started,'scope':'One concrete production-format instance supplements the independently checked uniform symbolic schema. Does not prove all numeric decoding lemmas or C0 proof-search calibration.'}
(P/'pra12-numeric-calibration.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))

