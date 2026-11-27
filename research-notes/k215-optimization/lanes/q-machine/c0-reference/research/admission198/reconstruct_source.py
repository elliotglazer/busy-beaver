"""Reconstruct the winning source by one explicit repeated reassociation.

Only Python's standard library is used; no search cache or compiler is read.
"""
from pathlib import Path
from hashlib import sha256
import argparse
import json

OLD = "13cc4c00a16fd75ae2c670a01e53022494f66cb30b51431f2ff9e3ef0901f4c1"
NEW = "93527d979a0144909230efe12b4e3b53683d5174dc18811b4183c30005343840"


def main(old_path, output):
    raw = old_path.read_bytes()
    assert sha256(raw).hexdigest() == OLD
    rows = json.loads(raw)
    leaves = {path: (op, argument) for path, op, argument in rows}
    assert len(leaves) == len(rows) == 3194
    def tree(path):
        return leaves[path] if path in leaves else (tree(path + '0'), tree(path + '1'))
    before = ((('CI', 1), ('CI', 1)), ('CC', 2))
    after = (('CI', 1), (('CI', 1), ('CC', 3)))
    replacements = 0
    def transform(node):
        nonlocal replacements
        if node == before:
            replacements += 1
            return after
        if isinstance(node[0], str):
            return node
        return transform(node[0]), transform(node[1])
    new_rows = []
    def flatten(node, path=''):
        if isinstance(node[0], str):
            new_rows.append([path, *node])
        else:
            flatten(node[0], path + '0')
            flatten(node[1], path + '1')
    flatten(transform(tree('')))
    encoded = (json.dumps(new_rows, separators=(',', ':')) + '\n').encode('ascii')
    assert replacements == 53
    assert sha256(encoded).hexdigest() == NEW
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_bytes(encoded)
    print(json.dumps({'passed': True, 'replacements': replacements, 'source_sha256': NEW,
                      'source_leaves': len(new_rows)}))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('old_source', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    main(args.old_source, args.output)
