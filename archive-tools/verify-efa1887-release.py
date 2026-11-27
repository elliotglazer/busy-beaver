from pathlib import Path
import argparse, hashlib, json, subprocess, tempfile, time

ap = argparse.ArgumentParser()
for flag in ['source', 'manifest-sha256', 'node', 'work-root', 'out']:
    ap.add_argument('--' + flag, required=True)
a = ap.parse_args()
source = Path(a.source).resolve()
data = (source / 'MANIFEST.json').read_bytes()
assert hashlib.sha256(data).hexdigest() == a.manifest_sha256
files = {m['path']: m for m in json.loads(data)['files']}
work = Path(tempfile.mkdtemp(prefix='efa1887-root-replay-', dir=a.work_root))
for name, meta in files.items():
    src, dst = (source / name).resolve(), (work / name).resolve()
    assert src.is_relative_to(source) and dst.is_relative_to(work)
    b = src.read_bytes()
    assert len(b) == meta['bytes'] and hashlib.sha256(b).hexdigest() == meta['sha256'], name
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_bytes(b)
(work / 'MANIFEST.json').write_bytes(data)
checks = []
for name in ['verify-transfer.mjs', 'rebuild.mjs', 'semantic.mjs', 'independent.mjs', 'verify-corruptions.mjs']:
    start = time.monotonic()
    p = subprocess.run([a.node, name], cwd=work, capture_output=True, text=True)
    checks.append({'command': ['node', name], 'exit_code': p.returncode,
                   'seconds': time.monotonic()-start, 'stdout': p.stdout, 'stderr': p.stderr})
    Path(a.out).write_text(json.dumps({'complete': False, 'work': str(work), 'checks': checks}, indent=2)+'\n')
    assert p.returncode == 0, checks[-1]
    print(json.dumps({'check': name, 'passed': True, 'seconds': round(checks[-1]['seconds'], 2)}), flush=True)
exporter = """import {writeFileSync} from 'node:fs';
import {makeVM} from './vm.mjs';
import {headerMachine} from './backend/research/header.mjs';
import {denseLoader} from './loader.mjs';
const vm=makeVM(6,true),h=headerMachine(vm,'group','decode');
writeFileSync('root-raw.json',JSON.stringify(Array.from(denseLoader(h.table,vm.initial,8).table))+'\\n');
"""
(work / 'root-export-raw.mjs').write_text(exporter, encoding='utf-8')
subprocess.run([a.node, 'root-export-raw.mjs'], cwd=work, check=True, capture_output=True, text=True)
raw = json.loads((work / 'root-raw.json').read_text())
mask = (work / 'mask.bin').read_bytes()
mapping = json.loads((work / 'map.json').read_text())['map']
assert len(raw) == len(mask) == 2 * len(mapping)
assert set(mask) <= {0, 1} and mapping[0] == 0
literal = {}
for line in (work / 'efa1887.tm').read_text().splitlines():
    q, b, w, d, z = line.split()
    q, b, w, z = map(int, (q, b, w, z))
    assert (q,b) not in literal and b in (0,1) and w in (0,1) and d in ('L','R')
    assert 0 <= q < 1887 and 0 <= z <= 1887
    literal[q,b] = 4*z + 2*(d == 'R') + w
assert set(literal) == {(q,b) for q in range(1887) for b in (0,1)}
def image(q):
    if q == len(mapping):
        return 1887
    assert 0 <= q < len(mapping)
    z = mapping[q]
    assert isinstance(z,int) and 0 <= z < 1887
    return z
def valid_row(i, table):
    return table[image(i//2),i%2] == 4*image(raw[i]//4) + raw[i]%4
images, halt_rows = set(), 0
for i, used in enumerate(mask):
    if used:
        assert valid_row(i, literal), i
        images.add(image(i//2))
        halt_rows += raw[i]//4 == len(mapping)
assert images == set(range(1887)) and halt_rows == 1 and sum(mask) == 3922
mutated = dict(literal)
mutated[0,0] ^= 1
assert mask[0] and not valid_row(0, mutated)
for name, meta in files.items():
    b = (work / name).read_bytes()
    assert len(b) == meta['bytes'] and hashlib.sha256(b).hexdigest() == meta['sha256'], (name,'changed')
report = {'complete': True, 'manifest_sha256': a.manifest_sha256, 'source': str(source), 'work': str(work),
          'files': len(files), 'checks': checks, 'all_manifest_files_unchanged': True,
          'python_certificate': {'raw_states': len(mapping), 'working_images': len(images),
                                 'covered_rows': sum(mask), 'halt_rows': halt_rows,
                                 'first_write_mutation_rejected': True},
          'node_version': subprocess.check_output([a.node,'--version'], text=True).strip()}
Path(a.out).write_text(json.dumps(report,indent=2)+'\n', encoding='utf-8')
print(json.dumps({'complete': True, 'files': len(files), 'python_certificate': report['python_certificate']}), flush=True)

