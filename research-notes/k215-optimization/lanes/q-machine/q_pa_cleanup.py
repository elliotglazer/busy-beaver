"""Price replacing the fixed bridge's obsolete freshness comparisons by cleanup."""
from pathlib import Path
from itertools import permutations
import hashlib
import json
import q_pa_driver as q
from binary_parser_core import clear

HERE = Path(__file__).resolve().parent


def replace_guard(root, start, end, replacement):
    """Keep the final open CB1 while deleting its closed left sibling.

    Collapsing a right child removes a1 from its path, so no outward CC is
    permitted; its outward CB count is unaffected. The converse applies
    when collapsing a left child. The whole-program CFG is checked below.
    """
    used = 0
    def go(node, offset=0):
        nonlocal used
        stop = offset+q.sp.size(node)
        if stop <= start or end <= offset:return node
        if start <= offset and stop <= end:
            assert q.s.boundary(node) == (0,0,False)
            if offset == start:
                used += 1
                return replacement
            return None
        assert not q.s.leaf(node)
        left = go(node[0],offset)
        right = go(node[1],offset+q.sp.size(node[0]))
        if left is None and right is not None:
            assert q.s.boundary(right)[1] == 0
            return right
        if right is None and left is not None:
            assert q.s.boundary(left)[0] == 0
            return left
        return None if left is None else (left,right)
    result = go(root)
    assert used == 1
    return result


def main():
    old_path = HERE/'q-pa-dummy2.sites.json'
    raw = old_path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == '1419d527af013c0d31974ef10ec307361b82e61cb38e3fce868edf44ff63d3c0'
    old_rows = json.loads(raw)
    old = q.s.tree(old_rows)
    start = 3658+len(old_rows)-len(q.pa.rows)
    end = 3692+len(old_rows)-len(q.pa.rows)
    assert (start,end) == (3197,3231)
    assert old_rows[end][1:] == ['CB',1]
    assert all(q.s.boundary(t) == (0,0,False) for t in q.sp.closed_forest(old,start,end))
    old_cfg = q.s.graph_intervals(old_rows)
    candidates = []
    for order in permutations((3,4,5)):
        a,b,c = map(clear,order)
        for association,block in [('left',((a,b),c)),('right',(a,(b,c)))]:
            new = replace_guard(old,start,end,block)
            rows = q.s.sites(new)
            cfg = q.s.graph_intervals(rows)
            assert cfg == q.s.graph_arithmetic(rows)[0]
            delta = q.sp.size(block)-(end-start)
            def remap(i):
                if i <= start:return i
                assert i >= end, ('External entry into old guard interior',i)
                return i+delta
            for i in list(range(start))+list(range(end,len(old_rows))):
                j = remap(i)
                assert rows[j][1:] == old_rows[i][1:]
                assert cfg[j] == [old_cfg[i][0],[remap(k) for k in old_cfg[i][1]]]
            outside = lambda rr:{p:(o,r) for p,o,r in rr if not p.startswith('10101001')}
            assert outside(old_rows) == outside(rows)
            candidates.append((q.s.metrics(new),order,association,new,block))
    best = min(candidates,key=lambda x:(x[0]['dag_nodes'],x[0]['maximum_zero_run'],x[0]['maximum_depth'],x[1],x[2]))
    metric,order,association,new,block = best
    new_raw = q.s.compact(q.s.sites(new))
    out = HERE/'q-pa-cleanup.sites.json'
    out.write_bytes(new_raw)
    report = {'status':'UNGUARDED_BRIDGE_CLEANUP_PRICED','source':str(out),
              'source_sha256':hashlib.sha256(new_raw).hexdigest(),
              'old_source_sha256':hashlib.sha256(raw).hexdigest(),
              'old_metrics':q.s.metrics(old),'metrics':metric,
              'replacement_interval':[start,end],'clear_register_order':order,'association':association,
              'old_leaves':end-start,'new_leaves':q.sp.size(block),
              'preserved_final_return_instruction':old_rows[end],
              'unchanged_outside_block_effects_and_CFG':True,'outside_AX_paths_unchanged':True,
              'all_prices':[{'metrics':m,'order':o,'association':a} for m,o,a,_,_ in candidates],
              'scope':'Source price only. Selector/cache cleanup and unconditional bridge require the separate semantic check.'}
    (HERE/'q-pa-cleanup-source.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k != 'all_prices'}))


if __name__ == '__main__':main()
