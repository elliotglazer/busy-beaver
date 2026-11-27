"""At most 64 sequential AWS chunks, generated only immediately before their check.

Root supplies the existing run_step(args, phase, cwd, timeout, log) adapter,
which sets its LOG and invokes the unchanged Windows Job runner. That runner
must enforce the current disk reserve and process/job memory limits. Stage
only accepted Q218 cache modules once in out/Q218; preserve their source pins.
This module neither starts jobs at import nor compiles on the local laptop.
"""
from pathlib import Path
import datetime, hashlib, json, re, sys, time

GENERATOR_SHA = '0913ccb3e292687d32d6cc2fec4ac48592360b3b176b5c5e94cbaa805ab8f7a1'
SOURCE_SHA = '70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
PLAN_SHA = '8b2410aab621524abf80e27c49236c365d1f75cd4cfcec43e39750c0997c57ae'
REUSE = {2, 3, 10, 28, 541, 542, 543, 4701}

def sha(p):
    with Path(p).open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def save_new(p, obj):
    with Path(p).open('x', encoding='utf-8', newline='\n') as f:
        json.dump(obj, f, indent=2)
        f.write('\n')

def validate_audit(module_text, audit_text, log_text, namespace, branches):
    local = re.findall(r'^theorem (local_\w+)\s*:', module_text, re.M)
    assert len(local) == branches and len(set(local)) == branches
    expected = [namespace + '.' + n for n in local + ['checked_range', 'coverage_range']]
    requested = re.findall(r'^#print axioms (\S+)\s*$', audit_text, re.M)
    assert requested == expected, 'Audit must name every local root and both range roots'
    matches = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log_text)
    assert len(matches) == len(expected), 'Missing, duplicate, or unexpected audit result'
    found = {}
    for name, names in matches:
        assert name not in found
        found[name] = {x.strip() for x in names.split(',') if x.strip()}
    assert set(found) == set(expected)
    for name in expected:
        allowed = {'propext'}
        if name.endswith('.checked_range'):
            allowed |= {'Quot.sound'}
        elif name.endswith('.coverage_range'):
            allowed |= {'Classical.choice', 'Quot.sound'}
        assert found[name] <= allowed, (name, found[name])
    return {name: sorted(found[name]) for name in expected}

def plan_chunks(rows, start, stop, max_sites=6):
    """Only plan small index triples; no Lean source is generated here."""
    assert len(rows) == 4702
    assert all(type(x) is int for x in (start, stop, max_sites))
    assert 0 <= start < stop <= 4702 and 1 <= max_sites <= 8
    chunks = []
    cursor = start
    while cursor < stop:
        end, branches = cursor, 0
        while end < min(cursor + max_sites, stop):
            cost = 0 if end in REUSE else 2 if rows[end][1] == 'CD' else 1
            if branches + cost > 12:
                break
            end += 1
            branches += cost
        assert cursor < end and branches <= 12
        chunks.append((cursor, end, branches))
        assert len(chunks) <= 64, 'Requested range exceeds 64 bounded chunks'
        cursor = end
    return chunks


def run_queue(*, generator, source, out, lean, run_step, start, stop, max_sites=6):
    """Run one bounded queue, stop on first failure, retain source/log/receipts.

    run_step must raise on failed exit, timeout, or resource limit. Root retains
    its existing 120s, -M4096, process 16GiB/job 96GiB, 4GiB disk-reserve runner.
    The generator is capped at 15s by the same runner; it enforces its own 10s
    generation and output-size bounds. No resource overrides enter Lean source.
    """
    generator, source, out, lean = map(Path, (generator, source, out, lean))
    remote_root = Path('C:/K215Proof/Champions20261113').resolve()
    assert sys.platform == 'win32' and out.resolve().is_relative_to(remote_root)
    assert out.is_dir() and (out / 'Q218').is_dir(), 'Stage accepted caches first'
    assert sha(generator) == GENERATOR_SHA and sha(source) == SOURCE_SHA
    rows = json.loads(source.read_text(encoding='utf-8'))
    assert len(rows) == 4702
    chunks = plan_chunks(rows, start, stop, max_sites)
    queue_start, queue_stop = start, stop
    queue_name = f'q218-queue{start:04d}_{stop:04d}'
    queue_plan_sha = hashlib.sha256(json.dumps(chunks, separators=(',', ':')).encode()).hexdigest()
    save_new(out / (queue_name + '-plan.json'),
             {'utc': utc(), 'start': start, 'stop': stop, 'max_sites': max_sites,
              'max_chunks': 64, 'max_new_branches': 12, 'chunks': chunks,
              'source_sha256': SOURCE_SHA, 'generator_sha256': GENERATOR_SHA,
              'resolved_source_plan_sha256': PLAN_SHA, 'queue_plan_sha256': queue_plan_sha})
    records = []
    summary = out / (queue_name + '-results.jsonl')
    with summary.open('x', encoding='utf-8', newline='\n') as journal:
        for start, stop, branches in chunks:
            assert 1 <= stop-start <= 8 and branches <= 12
            actual = sum(2 if rows[i][1] == 'CD' else 1
                         for i in range(start, stop) if i not in REUSE)
            assert actual == branches
            stem = f'Chunk{start:04d}_{stop:04d}'
            namespace = 'Q218.Coverage64.' + stem
            folder = out / 'Q218' / 'Coverage64'
            generated = folder / (stem + '.json')
            paths = [folder / (stem + suffix) for suffix in ('.lean', 'Audit.lean')]
            rec = {'utc': utc(), 'start': start, 'stop': stop, 'branches': branches,
                   'generator_sha256': GENERATOR_SHA, 'source_sha256': SOURCE_SHA,
                   'frame': 64, 'fuel': 600, 'queue_plan_sha256': queue_plan_sha, 'checks': [], 'pass': False}
            started = time.monotonic()
            try:
                genlog = out / (stem + '.generation.log')
                assert not genlog.exists()
                run_step([sys.executable, '-X', 'utf8', '-B', str(generator),
                          '--source', str(source), '--accepted-dir', str(out/'Q218'),
                          '--out-dir', str(folder), '--start', str(start),
                          '--count', str(stop-start)], 'GENERATE_' + stem,
                         cwd=out, timeout=15, log=genlog)
                meta = json.loads(generated.read_text(encoding='utf-8'))
                assert (meta['start'], meta['stop'], meta['new_runtime_branch_count']) == (start, stop, branches)
                assert meta['all_resolved_plan_sha256'] == PLAN_SHA
                assert meta['source_sha256'] == SOURCE_SHA and meta['module'] == namespace
                assert meta['frame'] == 64 and meta['fuel'] == 600
                assert sha(paths[0]) == meta['module_sha256'] and sha(paths[1]) == meta['audit_sha256']
                assert paths[0].stat().st_size <= 98304 and paths[1].stat().st_size <= 8192
                module_text, audit_text = [p.read_text(encoding='utf-8') for p in paths]
                assert not re.search(r'\b(sorry|admit|axiom|native_decide|set_option)\b', module_text)
                assert re.findall(r'^public import (\S+)$', module_text, re.M) == ['Q218.Frame64ControlPacket']
                rec['manifest_sha256'] = sha(generated)
                for p in paths:
                    log = p.with_name(p.name + '.log')
                    olean = p.with_suffix('.olean')
                    assert not log.exists() and not olean.exists()
                    row = {'name': p.relative_to(out).as_posix(), 'sha256': sha(p), 'pass': False}
                    rec['checks'].append(row)
                    tick = time.monotonic()
                    try:
                        run_step([str(lean), '-j1', '-M4096', '-o', str(olean), str(p)],
                                 'CHECK_' + stem, cwd=out, timeout=120, log=log)
                        assert olean.is_file()
                        assert sha(p) == row['sha256'], 'Source changed during compile'
                        assert log.is_file() and log.stat().st_size <= 1048576
                        text = log.read_text(encoding='utf-8', errors='replace')
                        assert 'sorryAx' not in text and "declaration uses 'sorry'" not in text
                        if p == paths[1]:
                            rec['axioms'] = validate_audit(module_text, audit_text, text, namespace, branches)
                        row.update({'pass': True, 'olean_sha256': sha(olean), 'log_sha256': sha(log)})
                    finally:
                        row['seconds'] = time.monotonic() - tick
                rec['pass'] = True
            except Exception as ex:
                rec['error'] = repr(ex)
            rec['seconds'] = time.monotonic() - started
            rec['finished_utc'] = utc()
            save_new(out / (stem + '.result.json'), rec)
            journal.write(json.dumps(rec) + '\n')
            journal.flush()
            records.append(rec)
            print('Q218_CHUNK_RESULT=' + json.dumps(rec), flush=True)
            if not rec['pass']:
                raise RuntimeError('Q218 queue stopped; retained failing chunk ' + stem)
    save_new(out / (queue_name + '-complete.json'),
             {'utc': utc(), 'pass': True, 'start': queue_start, 'stop': queue_stop,
              'queue_plan_sha256': queue_plan_sha, 'chunks': records,
              'scope': f'{queue_stop-queue_start} source sites only; no global coverage or startup theorem'})
    return records
