"""Bind the shorter dummy2 candidate, preserving the immutable Q233 package."""
from pathlib import Path
import hashlib
import json
import q_pa_driver as q
from package_q233 import write_once

HERE = Path(__file__).resolve().parent
sha = lambda p:hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    source = HERE/'q-pa-dummy2.sites.json'
    allocation = HERE/'q-pa-dummy2-allocation'
    native_path = allocation/'candidate.native.tm'
    previous_path = HERE/'q233-summary.json'
    previous_bytes = previous_path.read_bytes()
    previous = json.loads(previous_bytes)
    assert previous['dense_sha256'] == '30228426e10492e7f1d959317e70cbae803af909cf9e8a4db01f0cf157e964fe'
    for name,key in [('dense_table','dense_sha256'),('native_table','native_sha256'),('source','source_sha256')]:
        assert sha(Path(previous[name])) == previous[key]
    runtime_path = allocation/'runtime64.json'
    runtime = json.loads(runtime_path.read_text())
    assert runtime['status'] == 'PASS' and runtime['cases_checked'] == runtime['expected_cases'] == 4374
    assert not runtime['native_box_mismatches'] and runtime['max_extra'] == 1
    assert runtime['source_sha256'] == sha(source) and runtime['table_sha256'] == sha(native_path)
    raw = native_path.read_bytes()
    assert raw.startswith(b'#! start 74\n')
    table = q.pa.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n',1))
    labels = [74]+sorted({s for s,b in table}-{74})
    assert len(labels) == 229 and set(table) == {(s,b) for s in labels for b in (0,1)}
    mapping = {s:i for i,s in enumerate(labels)}
    mapping[254] = 229
    dense = ''.join(f'{mapping[s]} {b} {w} {"R" if d == 1 else "L"} {mapping[t]}\n'
                    for s in labels for b in (0,1) for w,d,t in [table[s,b]]).encode()
    inverse = {v:k for k,v in mapping.items()}
    for line in dense.decode().splitlines():
        s,b,w,d,t = line.split()
        assert table[inverse[int(s)],int(b)] == (int(w),1 if d == 'R' else -1,inverse[int(t)])
    expected = json.loads((HERE/'pa-q-first-ax-bootstrap.json').read_text())
    state,head,tape = 74,0,set()
    for step in range(expected['steps']):
        assert state != 254
        w,d,state = table[state,int(head in tape)]
        if w:tape.add(head)
        else:tape.discard(head)
        head += d
    relative = sorted(i-head for i in tape)
    assert state == 84 and head == expected['head']
    assert relative == expected['final_frame']['relative_ones']
    rows = json.loads(source.read_text())
    entry_bits = ''.join(str(int(i in relative)) for i in range(77))
    assert [i for i,(p,_,_) in enumerate(rows) if entry_bits.startswith(p)] == [50]
    checked = json.loads((HERE/'q-pa-dummy2-check.json').read_text())
    assert checked['status'] == 'PASS_CONSTANT2_AX_AND_COMMANDS' and checked['source_sha256'] == sha(source)
    out = HERE/'q229-dummy2'
    out.mkdir(exist_ok=True)
    write_once(out/'machine.native.tm',raw)
    write_once(out/'machine.tm',dense)
    summary = {
        'status':'RESEARCH_Q229_SOURCE_RUNTIME_STARTUP_CHECKED','states':229,'symbols':2,
        'initial_tape':'all zero','dense_start':0,'dense_halt':229,'native_start':74,'native_halt':254,
        'source':str(source),'source_sha256':sha(source),'source_metrics':q.s.metrics(q.s.tree(rows)),
        'native_table':str(out/'machine.native.tm'),'native_sha256':sha(out/'machine.native.tm'),
        'dense_table':str(out/'machine.tm'),'dense_sha256':sha(out/'machine.tm'),'dense_native_identity':True,
        'additional_initializer_states':0,
        'startup':{'steps':expected['steps'],'entry_ordinal':50,'gap':77,'complete_tape_checked':True,
                   'logical_registers':expected['final_frame']['logical_registers'],
                   'physical_file':expected['final_frame']['physical_file']},
        'runtime':{'cases':4374,'base_gap':64,'arbitrary_additional_gap':True,
                   'native_boxes_unchanged':True,'receipt':str(runtime_path),'receipt_sha256':sha(runtime_path)},
        'dummy_output_contract':checked,
        'calibration':str(HERE/'dummy2-calibration.txt'),'calibration_sha256':sha(HERE/'dummy2-calibration.txt'),
        'unchanged_theory_and_compiler_base':str(HERE/'pa-driver-q-calibration.txt'),
        'Q233_preserved_summary_sha256':hashlib.sha256(previous_bytes).hexdigest(),
        'changes':'Only the closed U(d,h) output block is replaced by a constant2 push. '
                  'Rho8, all nine Q rows, the fixed bridge, guard and outer driver retain their contracts.',
        'scope':'Conventional Con(Q) calibration and complete Python source/runtime/startup checks. '
                'No new kernel theorem, internal PA proof, or weak-base independence claim.'}
    output = (json.dumps(summary,indent=2)+'\n').encode()
    write_once(out/'artifact.json',output)
    write_once(HERE/'q229-summary.json',output)
    assert previous_path.read_bytes() == previous_bytes
    print(json.dumps({k:summary[k] for k in ('status','states','source_sha256','dense_sha256','native_sha256')}))


if __name__ == '__main__':main()
