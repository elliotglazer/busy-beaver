"""Replay the full-NF optimization against the vendored NF173 program."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import json
import shutil
import sys
from zipfile import ZipFile

import check_phases
from independent_frames import flow

HERE = Path(__file__).resolve().parent
MACHINE = HERE / 'machine'
ARCHIVE = HERE.parents[1] / 'upstream/wlad-svennik/notes/nf-bb173/NF173_Portable_Verification.zip'

def digest(data):
    return hashlib.sha256(data).hexdigest()

def parse(data):
    lines = data.decode().splitlines()
    return lines[0], {(q, int(b)): (int(w), m, t)
                      for q, b, w, m, t in (line.split() for line in lines[1:])}

def main():
    with ZipFile(ARCHIVE) as archive:
        source = archive.read('NF173_Portable_Verification/machine/source.sites.json')
        original_table = archive.read('NF173_Portable_Verification/machine/candidate.tm')
    assert digest(source) == 'ce0fb9873e0546d3c691c50ed7f1ec1f04729e5fc961bc6e24f825a35e1cb702'
    before = json.loads(source)
    after = json.loads((MACHINE/'source.sites.json').read_bytes())
    layout = []
    for address, opcode, argument in before:
        for prefix in ('111', '110111'):
            if address.startswith(prefix):
                tail = address[len(prefix):]
                for old, new in (('0', '00'), ('10', '01'), ('11', '1')):
                    if tail.startswith(old):
                        address = prefix + new + tail[len(old):]
                        break
                else:
                    raise ValueError('incomplete rotation prefix')
                break
        layout.append([address, opcode, argument])
    assert layout == after
    assert flow(before) == flow(after)
    address_changes = sum(a[0] != b[0] for a, b in zip(before, after))
    assert address_changes == 70

    from ast import literal_eval
    start, table = parse((HERE/'search/candidate.tm').read_bytes())
    donor_start, donor = parse(original_table)
    assert digest(original_table) == 'ca0c0924b4f4008b19fd2b63f5c07b244c4573ad338dcd5b8267cf2e7a02990a'
    for root, right, fresh in [('det171040', 'det168485', 'rot174'),
                               ('d:158', 'd:164', 'rot175')]:
        assert donor[root, 1] == (1, 'R', right)
        moved = donor[root, 0][2]
        donor[fresh, 0] = (0, 'R', moved)
        donor[fresh, 1] = (1, 'R', donor[right, 0][2])
        donor[root, 0] = (0, 'R', fresh)
        donor[root, 1] = (1, 'R', donor[right, 1][2])
        del donor[right, 0], donor[right, 1]
    assert (start, table) == (donor_start, donor)
    opts = json.loads((HERE/'search/macro-options.json').read_bytes())
    assert len(opts) == 6 and all(len(v) == 1 for v in opts.values())
    for row, actions in opts.items():
        table[literal_eval(row)] = tuple(actions[0])
    assert (start, table) == parse((MACHINE/'candidate.tm').read_bytes())
    with TemporaryDirectory() as temporary:
        root = Path(temporary)
        for file in MACHINE.iterdir():
            shutil.copyfile(file, root/file.name)
        receipt = check_phases.check(root, 'traces.gz')
    receipt.pop('seconds')
    receipt['changed_source_addresses'] = address_changes
    receipt['original_source_sha256'] = digest(source)
    receipt['changed_macro_rows'] = len(opts)
    print(json.dumps(receipt, indent=2))
    return receipt

if __name__ == '__main__':
    main()

