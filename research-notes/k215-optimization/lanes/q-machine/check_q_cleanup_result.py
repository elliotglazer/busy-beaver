"""Finish the bounded guard-removal experiment without promoting a tie."""
from pathlib import Path
import hashlib
import json
import q_pa_driver as q

HERE = Path(__file__).resolve().parent
sha = lambda p:hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    best_path = HERE/'q229-summary.json'
    best_raw = best_path.read_bytes()
    best = json.loads(best_raw)
    assert best['dense_sha256'] == 'a5029be75d7620d08fb2ed98e4d674d74ad9c121058f6f4390834af932f96c2b'
    assert sha(Path(best['dense_table'])) == best['dense_sha256']
    assert sha(Path(best['native_table'])) == best['native_sha256']
    allocation = HERE/'q-pa-cleanup-allocation'
    native = allocation/'candidate.native.tm'
    runtime = json.loads((allocation/'runtime64.json').read_text())
    assert runtime['status'] == 'PASS'
    assert runtime['cases_checked'] == runtime['expected_cases'] == 4334
    assert runtime['table_sha256'] == sha(native)
    table = q.pa.b.read_table(native.read_bytes().replace(b'#! start 74\n',b'#! start 0\n',1))
    assert len(table) == 458
    expected = json.loads((HERE/'pa-q-first-ax-bootstrap.json').read_text())
    state,head,tape = 74,0,set()
    for tick in range(expected['steps']):
        assert state != 254
        w,d,state = table[state,int(head in tape)]
        if w:tape.add(head)
        else:tape.discard(head)
        head += d
    relative = sorted(i-head for i in tape)
    assert state == 84 and head == expected['head']
    assert relative == expected['final_frame']['relative_ones']
    source = HERE/'q-pa-cleanup.sites.json'
    rows = json.loads(source.read_text())
    bits = ''.join(str(int(i in relative)) for i in range(77))
    assert [i for i,(p,_,_) in enumerate(rows) if bits.startswith(p)] == [50]
    before = json.loads((HERE/'q-pa-dummy2-allocation/allocation.json').read_text())
    after = json.loads((allocation/'allocation.json').read_text())
    assert best_path.read_bytes() == best_raw
    report = {'status':'VALID_EQUAL_SIZE_CLEANUP_ALTERNATIVE','states':229,
              'state_saving':0,'promote_over_Q229':False,
              'source_DAG_change':[209,205],'source_leaf_change':[3351,3323],
              'retained_source_nodes_change':[before['fixed_nodes'],after['fixed_nodes']],
              'synthesized_source_nodes_change':[before['new_nodes'],after['new_nodes']],
              'runtime_cases':4334,'startup_steps':expected['steps'],'startup_gap':77,
              'full_startup_tape_head_state_checked':True,
              'source_sha256':sha(source),'native_sha256':sha(native),
              'Q229_summary_sha256_unchanged':hashlib.sha256(best_raw).hexdigest(),
              'decision':'Preserve Q229 as current best. Guard removal is sound and simpler, '
                         'but the smaller source loses enough native PA sharing to tie229 states.',
              'search_boundary':'Twelve cleanup orders/associations were priced at source level; '
                                'one was allocated and fully replayed. No claim that every physical layout ties.',
              'scope':'Bounded research comparison, not a kernel theorem.'}
    (HERE/'q-pa-cleanup-result.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':main()
