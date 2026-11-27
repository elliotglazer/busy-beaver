"""Replay the whole Q233 blank prefix and bind the research evidence."""
from pathlib import Path
import hashlib
import json
import q_pa_driver as q

HERE = Path(__file__).resolve().parent
SOURCE = HERE/'q-pa-driver-optimized.sites.json'
ALLOCATION = HERE/'q-pa-driver-allocation'
OUTPUT = HERE/'q233-pa-driver'


def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()


def write_once(path, data):
    if path.exists(): assert path.read_bytes() == data, ('Immutable output changed',path)
    else: path.write_bytes(data)


def main():
    pins = {
        'q280-alias2/machine.tm':'41dedd0b7ec1d21f3c65cbce25fd4af99e5a1982b42fcb191f1aede1eb68880e',
        'q283-merged-predecessor/machine.tm':'d5e8ace37033679449a3455e31e14de248d77e997c67ed45565eb1ea0c01ca23',
        'q-explicit-start/machine.tm':'9ff5377f6d68cb8c0cb704ee1055b3390c4abdda33dd7f47aec1db9870ddbd22',
        'q-alias2-native-vars.sites.json':'a7c84fd4a96b81d270c69c22011f423009de189a46df47dc763e15baffe4ebfd'}
    for name,want in pins.items(): assert sha(HERE/name) == want, name
    runtime_path = ALLOCATION/'runtime64.json'
    runtime = json.loads(runtime_path.read_text())
    assert runtime['status'] == 'PASS' and runtime['cases_checked'] == runtime['expected_cases'] == 4452
    assert not runtime['native_box_mismatches']
    assert runtime['frame_gap_constant'] == 64 and runtime['max_extra'] == 1
    assert runtime['source_sha256'] == sha(SOURCE)
    native_path = ALLOCATION/'candidate.native.tm'
    native = native_path.read_bytes()
    assert native.startswith(b'#! start 74\n') and sha(native_path) == runtime['table_sha256']
    table = q.pa.b.read_table(native.replace(b'#! start 74\n',b'#! start 0\n',1))
    states = sorted({a for a,b in table})
    assert len(states) == 233 and 254 not in states
    assert set(table) == {(a,b) for a in states for b in (0,1)}
    assert all(v[2] in states or v[2] == 254 for v in table.values())
    expected = json.loads((HERE/'pa-q-first-ax-bootstrap.json').read_text())
    rows = json.loads(SOURCE.read_text())
    assert rows[50][0] == expected['final_frame']['path']
    for key in expected['used_rows']:
        assert table[tuple(key)] == q.pa.T[tuple(key)]
    state,head,tape = 74,0,set()
    used = set()
    for step in range(expected['steps']):
        key = state,int(head in tape)
        used.add(key)
        assert state != 254
        w,d,state = table[key]
        if w: tape.add(head)
        else: tape.discard(head)
        head += d
    assert state == 84 and head == expected['head']
    assert sorted(i-head for i in tape) == expected['final_frame']['relative_ones']
    assert sorted(used) == [tuple(x) for x in expected['used_rows']]

    labels = [74]+[s for s in states if s != 74]
    renaming = {s:i for i,s in enumerate(labels)}
    renaming[254] = 233
    dense = ''.join(f'{renaming[s]} {b} {w} {"R" if d == 1 else "L"} {renaming[t]}\n'
                    for s in labels for b in (0,1) for w,d,t in [table[s,b]]).encode()
    # Independent reverse map confirms every dense action recovers the native row.
    inverse = {v:k for k,v in renaming.items()}
    for line in dense.decode().splitlines():
        s,b,w,d,t = line.split()
        assert table[inverse[int(s)],int(b)] == (int(w),1 if d == 'R' else -1,inverse[int(t)])
    source_check = json.loads((HERE/'q-pa-source-check.json').read_text())
    words_check = json.loads((HERE/'q-pa-command-words.json').read_text())
    assert source_check['status'] == 'PASS_Q_PA_SOURCE_COMPOSITION'
    assert source_check['source_sha256'] == sha(SOURCE)
    assert words_check['status'] == 'PASS_SYMBOLIC_COMMAND_IDENTITIES'
    OUTPUT.mkdir(exist_ok=True)
    write_once(OUTPUT/'machine.native.tm',native)
    write_once(OUTPUT/'machine.tm',dense)
    summary = {
        'status':'RESEARCH_Q233_SOURCE_RUNTIME_STARTUP_CHECKED',
        'states':233,'symbols':2,'initial_tape':'all zero','dense_start':0,'dense_halt':233,
        'native_start':74,'native_halt':254,'runtime_states':233,'additional_initializer_states':0,
        'source':str(SOURCE),'source_sha256':sha(SOURCE),'source_metrics':q.s.metrics(q.s.tree(rows)),
        'native_table':str(OUTPUT/'machine.native.tm'),'native_sha256':sha(OUTPUT/'machine.native.tm'),
        'dense_table':str(OUTPUT/'machine.tm'),'dense_sha256':sha(OUTPUT/'machine.tm'),
        'dense_native_identity':True,
        'startup':{'steps':expected['steps'],'entry_source_ordinal':50,'gap':77,
                   'logical_registers':expected['final_frame']['logical_registers'],
                   'physical_file':expected['final_frame']['physical_file'],
                   'full_tape_head_state_checked':True},
        'runtime':{'all_cases':4452,'base_gap':64,'arbitrary_extra_gap':True,
                   'minimum_gap_change':0,'maximum_gap_change':1,'native_boxes_unchanged':True,
                   'receipt':str(runtime_path),'receipt_sha256':sha(runtime_path)},
        'source_composition':source_check,'command_words':{'uniform_identities':18,
                   'pop_shifts':13,'push_shifts':11,'discard_shifts':12},
        'meaning':'Halts iff Q has a finite classical refutation, under the conventional '
                  'calibration and inherited logical/source contracts detailed in pa-driver-q-calibration.txt.',
        'calibration':str(HERE/'pa-driver-q-calibration.txt'),
        'calibration_sha256':sha(HERE/'pa-driver-q-calibration.txt'),
        'open_obligations':['Independent review of the new calibration package.',
                            'No new kernel-checked source/runtime endpoint or internal PA proof is provided.',
                            'The prior ground-calculus weak-base caveat is unchanged.'],
        'preserved_prior_pins':pins,
        'generator_sha256':sha(Path(__file__))}
    raw = (json.dumps(summary,indent=2)+'\n').encode()
    write_once(OUTPUT/'artifact.json',raw)
    write_once(HERE/'q233-summary.json',raw)
    print(json.dumps({k:summary[k] for k in ('status','states','additional_initializer_states',
                                          'dense_sha256','native_sha256','source_sha256','startup')}))


if __name__ == '__main__': main()
