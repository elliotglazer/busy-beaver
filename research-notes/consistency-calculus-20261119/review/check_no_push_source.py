"""Independent control-graph audit of the two successful-MP source deletions."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent.parent
OPS = {'inc': 'CI', 'dec': 'CD', 'breakTo': 'CB', 'continueTo': 'CC', 'halt': 'CH'}


def leaf(raw):
    m = re.fullmatch(r'\(\.(inc|dec|breakTo|continueTo) (\d+)\)', raw)
    if m:
        return OPS[m[1]], int(m[2])
    assert raw in ('.halt', '(.halt)'), raw
    return 'CH', None


def expand(node, prefix='', rows=None):
    if rows is None:
        rows = []
    if isinstance(node[0], str):
        rows.append([prefix, *node])
    else:
        expand(node[0], prefix+'0', rows)
        expand(node[1], prefix+'1', rows)
    return rows


def zf_original():
    file = ROOT / 'zf/baseline/ProofSources/M207/SourceTreeData.lean'
    text = file.read_text()
    nodes = {}
    for line in text.splitlines():
        m = re.fullmatch(r'def node(\d+) : Tree := \.node (\d+) node(\d+) node(\d+)', line)
        if m:
            nodes[int(m[1])] = nodes[int(m[3])], nodes[int(m[4])]
        else:
            m = re.fullmatch(r'def node(\d+) : Tree := \.leaf (.+)', line)
            if m:
                nodes[int(m[1])] = leaf(m[2])
    top = int(re.search(r'def sourceTree : Tree := node(\d+)', text)[1])
    return file, expand(nodes[top])


def pa_original():
    file = Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/formula-encoding/pa196-backend/upstream/PA196/Program.lean')
    text = file.read_text(encoding='utf-8')
    nodes = {}
    for name, rhs in re.findall(r'^def (\w+) : Tree := \.node (.+)$', text, re.M):
        args = re.findall(r'\(\.leaf (\(\.(?:inc|dec|breakTo|continueTo) \d+\)|\(\.halt\))\)|\b((?:node|x)\d+)\b', rhs)
        assert len(args) == 2
        nodes[name] = tuple(leaf(a) if a else nodes[b] for a, b in args)
    top = re.search(r'def trie : Tree := (\w+)', text)[1]
    return file, expand(nodes[top])


def graph(rows):
    leaves = {p: i for i, (p, op, arg) in enumerate(rows)}
    first = {}
    for i, (p, op, arg) in enumerate(rows):
        for k in range(len(p)+1):
            first.setdefault(p[:k], i)

    def locate(p):
        for k in range(len(p)+1):
            if p[:k] in leaves:
                assert set(p[k:]) <= {'0'}
                return leaves[p[:k]]
        return first[p]

    def after(p):
        val = int(p, 2)+1
        assert val < 2**len(p)
        return locate(f'{val:0{len(p)}b}')

    def cut(p, bit, count):
        end = len(p)
        while count:
            end -= 1
            assert end >= 0
            if p[end] == bit:
                count -= 1
        return p[:end]

    result = []
    for p, op, arg in rows:
        if op == 'CI': targets = [after(p)]
        elif op == 'CD': targets = [after(cut(p, '0', 1)), after(p)]
        elif op == 'CB': targets = [after(cut(p, '0', arg))]
        elif op == 'CC': targets = [locate(cut(p, '1', arg))]
        else:
            assert op == 'CH'
            targets = []
        result.append(targets)
    return result


def audit(name, source, original, changed, lo, hi):
    new = json.loads(changed.read_text())
    assert [r[1:] for r in new] == [r[1:] for i, r in enumerate(original) if not lo <= i < hi]
    oldg, newg = graph(original), graph(new)

    def remap(i):
        if i == lo:
            i = hi
        assert not lo < i < hi, ('external entry to deleted interior', i)
        return i if i < lo else i-(hi-lo)

    edges = 0
    incoming, outgoing = [], []
    for i, targets in enumerate(oldg):
        if lo <= i < hi:
            for t in targets:
                if not lo <= t < hi:
                    outgoing.append([i, t])
                    assert t == hi
            continue
        expected = [remap(t) for t in targets]
        assert newg[remap(i)] == expected, (i, targets, expected, newg[remap(i)])
        edges += len(targets)
        incoming.extend([i, t] for t in targets if lo <= t < hi)
    return {'theory': name, 'status': 'PASS', 'old_instructions': len(original),
            'new_instructions': len(new), 'deleted_half_open_span': [lo, hi],
            'all_surviving_control_edges_checked': edges,
            'deleted_subtree_incoming_edges': incoming,
            'deleted_subtree_outgoing_edges': outgoing,
            'original_published_source': str(source),
            'original_published_source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
            'new_source_sha256': hashlib.sha256(changed.read_bytes()).hexdigest()}


def main():
    zfpath, zfold = zf_original()
    papath, paold = pa_original()
    results = [
        audit('ZF', zfpath, zfold, ROOT/'zf/mp-no-zero-push207.sites.json', 4302, 4321),
        audit('PA', papath, paold, ROOT/'pa/no-success-push-original.sites.json', 3773, 3792),
    ]
    (ROOT/'review/no-zero-push-independent-source.json').write_text(json.dumps(results, indent=2)+'\n')
    print(json.dumps(results, indent=2))


if __name__ == '__main__':
    main()
