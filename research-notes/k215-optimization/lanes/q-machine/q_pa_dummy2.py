"""Replace PA-driver Q's inert U(d,h) output by the fixed true code2."""
from pathlib import Path
import hashlib
import json
import q_pa_driver as q

HERE = Path(__file__).resolve().parent
OLD = HERE/'q-pa-driver-optimized.sites.json'


def main():
    raw = OLD.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == '8c33d83a85b1ddfe523f6acd67559031eaa8c7cbc6784429f934a0f242616fa0'
    rows = json.loads(raw)
    tree = q.s.tree(rows)
    assert [r[1:] for r in rows[50:131]] == [r[1:] for r in q.pa.rows[50:131]]
    removed = q.sp.closed_forest(tree,50,131)
    assert len(removed) == 1 and q.s.boundary(removed[0]) == (0,0,False)
    replacement = q.mac['2']
    assert q.s.boundary(replacement) == (0,0,False)
    new = q.sp.apply_closed_splices(tree,{(50,131):replacement})
    nr = q.s.sites(new)
    g = q.s.graph_intervals(rows)
    ng = q.s.graph_intervals(nr)
    assert ng == q.s.graph_arithmetic(nr)[0]
    delta = q.sp.size(replacement)-81
    def remap(i):
        if i <= 50: return i
        assert i >= 131
        return i+delta
    for i in list(range(50))+list(range(131,len(rows))):
        j = remap(i)
        assert nr[j][1:] == rows[i][1:]
        assert ng[j] == [g[i][0],[remap(t) for t in g[i][1]]]
    old_outside = {p:(o,a) for p,o,a in rows if not p.startswith('10101001')}
    new_outside = {p:(o,a) for p,o,a in nr if not p.startswith('10101001')}
    assert old_outside == new_outside
    bootstrap = json.loads((HERE/'pa-q-first-ax-bootstrap.json').read_text())
    rel = set(bootstrap['final_frame']['relative_ones'])
    word = ''.join(str(int(i in rel)) for i in range(77))
    matches = [i for i,(p,_,_) in enumerate(nr) if word.startswith(p)]
    assert matches == [50]
    newraw = q.s.compact(nr)
    source = HERE/'q-pa-dummy2.sites.json'
    source.write_bytes(newraw)
    report = {'status':'DUMMY2_SOURCE_PRICED','old_source_sha256':hashlib.sha256(raw).hexdigest(),
              'source':str(source),'source_sha256':hashlib.sha256(newraw).hexdigest(),
              'old_metrics':q.s.metrics(tree),'new_metrics':q.s.metrics(new),
              'changed_original_interval':[50,131],'removed_leaves':81,
              'replacement_leaves':q.sp.size(replacement),
              'all_other_effects_and_CFG_edges_preserved':True,
              'outside_AX_paths_unchanged':True,'old_full_startup_frame_enters_new_ordinal':50,
              'replacement_first_path':nr[50][0],
              'scope':'Closed source replacement, price and entry compatibility; no allocation or new runtime claim yet.'}
    (HERE/'q-pa-dummy2-source.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':main()
