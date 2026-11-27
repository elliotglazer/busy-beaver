from pathlib import Path
import ast, base64, datetime, hashlib, json, re, subprocess, sys, zlib
ROOT = Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
BUILD = ROOT / 'lanes/champion-lean-build'
LANE = ROOT / 'lanes/pra-lean'
SHA = lambda data: hashlib.sha256(data).hexdigest()
def read_checked(path, expected):
    raw = path.read_bytes()
    assert SHA(raw) == expected, str(path)
    return raw
def write_once(path, raw):
    assert path.resolve().is_relative_to(ROOT.resolve())
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == raw, 'Refusing to replace different bytes: ' + str(path)
    else:
        path.write_bytes(raw)
def json_bytes(value):
    return (json.dumps(value, indent=2) + '\n').encode()
manifest_path = LANE / 'positive-tuple-instances-module.json'
manifest = json.loads(read_checked(manifest_path, '21f36a633a6eb0471450dba65569b105a4028b84637d03983c2d0c682cd66437'))
for rel, expected in manifest['source_and_dependency_pins'].items():
    read_checked(ROOT / rel, expected)
read_checked(Path(manifest['source_map']['path']), manifest['source_map']['sha256'])
read_checked(ROOT / manifest['source_map']['source'], manifest['source_map']['source_sha256'])
source = read_checked(Path(manifest['path']), manifest['sha256'])
audit = read_checked(Path(manifest['audit']['path']), manifest['audit']['sha256'])
module_path = 'Champion/PRA243/Proof/PositiveTupleInstances.lean'
audit_path = 'PositiveTupleInstancesAudit.lean'
inputs = {module_path: source, audit_path: audit}
hashes = {name: SHA(raw) for name, raw in inputs.items()}
accepted63 = json.loads((BUILD / 'next-lemmas63-results-retrieved.json').read_text())
reader = [x for x in accepted63['results'] if x['name'] == 'Champion/PRA243/Proof/IndexedTupleReading.lean']
assert len(reader) == 1 and reader[0]['pass'] is True
assert reader[0]['sha256'] == manifest['source_and_dependency_pins']['lanes/pra-lean/Proof/IndexedTupleReading.lean']
base = (BUILD / 'remote_next_lemmas71.py').read_bytes()
base_text = base.decode()
base_request = json.loads((BUILD / 'next-lemmas71-ssm.json').read_text())
encoded = re.search(r"FromBase64String\('([^']+)'\)", base_request['Parameters']['commands'][2]).group(1)
template_payload = zlib.decompress(base64.b64decode(encoded))
assert SHA(base) == '907f3148b6114856751d7798db57a54b1a6549488115d15682ceb420b85283d5'
assert SHA(template_payload) == '437a8363c5971dc5b83ea09a272aa2988b0e551522032bbcbebbedef196fe345'
assert base.replace(b'\r\n', b'\n') == template_payload
base_text = template_payload.decode()
nodes = {n.targets[0].id: n for n in ast.parse(base_text).body if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name)}
data = {name: base64.b64encode(raw).decode() for name, raw in inputs.items()}
lines = base_text.splitlines(keepends=True)
replacements = [('DATA', data), ('HASHES', hashes)]
for name, value in sorted(replacements, key=lambda x: nodes[x[0]].lineno, reverse=True):
    node = nodes[name]
    lines[node.lineno-1:node.end_lineno] = [name + '=' + repr(value) + '\n']
new_text = ''.join(lines).replace('next-lemmas71', 'next-lemmas72')
ast.parse(new_text)
assert 'timeout=120' in new_text and "'-j1','-M4096'" in new_text
assert 'MemoryLimit=16*2**30' in new_text and 'JobMemoryLimit=96*2**30' in new_text
assert 'free<4*2**30' in new_text
for module in re.findall(r'^public import (\S+)', source.decode(), re.M):
    stem = module.replace('.', '/')
    assert "('" + stem + "'," in new_text, 'Missing accepted import: ' + stem
assert manifest['depends_on_batch69'] is False
assert b'OccurrenceTupleAssembly' not in source
wrapper = new_text.encode()
payload = zlib.compress(wrapper, 9)
encoded_payload = base64.b64encode(payload).decode()
old_hash = SHA(base64.b64decode(encoded))
request = json.loads(json.dumps(base_request))
request['Comment'] = 'PRA positive original tuple instances: literal provenance, index preservation, and finite Boolean complement'
commands = [x.replace('next-lemmas71', 'next-lemmas72') for x in request['Parameters']['commands']]
assert commands[2].count(encoded) == 1
commands[2] = commands[2].replace(encoded, encoded_payload)
assert old_hash in commands[3]
commands[3] = commands[3].replace(old_hash, SHA(payload))
request['Parameters']['commands'] = commands
assert zlib.decompress(base64.b64decode(re.search(r"FromBase64String\('([^']+)'\)", commands[2]).group(1))) == wrapper
write_once(BUILD / 'project' / module_path, source)
write_once(BUILD / 'remote_next_lemmas72.py', wrapper)
write_once(BUILD / 'next-lemmas72-inputs.json', json_bytes(hashes))
write_once(BUILD / 'next-lemmas72-ssm.json', json_bytes(request))
check = subprocess.run([sys.executable, '-B', str(ROOT / 'review/check_champion_drafts.py')], capture_output=True, text=True, timeout=30)
assert check.returncode == 0, check.stdout + check.stderr
quarantine = json.loads(check.stdout)
assert quarantine['draft_anchors'] == 8 and quarantine['unregistered_sorries'] == 0 and quarantine['draft_import_violations'] == 0
report = {
    'timestamp_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'SOURCE_REVIEW_PASS_PENDING_REMOTE_COMPILATION',
    'module': manifest['module'], 'source_sha256': SHA(source), 'audit_sha256': SHA(audit),
    'source_manifest_sha256': SHA(manifest_path.read_bytes()),
    'source': manifest['source_map'], 'frozen_statement_check': quarantine,
    'statement_review': 'Per-occurrence negative-matrix expansion is complementary to the conjunction of its exact positive original instances at the same atom valuation. It is not the final PRA consistency or Horn theorem.',
    'binder_review': 'Only original language, finite source occurrence, matrix, quantifier-free evidence, actual grounded expansion and atom valuation. No lower extractor, validity oracle or Horn-refutation assumption.',
    'definition_review': 'Six constructors implement original NNF negation; positive copies the exact source index and closed tuple and proves literal provenance; allPositive preserves list order and multiplicity, with empty conjunction True.',
    'consumption_review': 'negative_origin consumes stored provenance and pinned rewAux_neg for substitution and embedding. positive consumes that identity and neg_neg. Final theorem consumes accepted tupleLeaves_holds63 at the original negated matrix.',
    'axiom_review': 'No custom axiom or placeholder in source; kernel axiom closure is not yet checked. Twelve #check and #print axioms probes are packaged.',
    'dependency': {'module': reader[0]['name'], 'sha256': reader[0]['sha256'], 'accepted_evidence': 'lanes/champion-lean-build/next-lemmas63-results-retrieved.json'},
    'batch': 72, 'submitted': False, 'local_compilation': False,
    'template_file_sha256': SHA(base), 'template_payload_sha256': SHA(template_payload),
    'template_difference': 'Saved template uses CRLF; request payload uses LF. Exact normalized bytes and both pinned hashes were checked; batch71 was not modified.',
    'wrapper_sha256': SHA(wrapper), 'compressed_payload_sha256': SHA(payload),
    'request_sha256': SHA((BUILD / 'next-lemmas72-ssm.json').read_bytes()),
    'reproduction': 'Run lanes/champion-lean-build/prepare_positive_tuple_instances72.py for identity checks and packet staging; submit next-lemmas72-ssm.json only through the authorized cloud route.',
    'remaining': manifest['remaining'] + ['Remote compilation, exact exported types and complete axiom closure before accepting this helper'],
    'sealed_this_turn': []
}
report_path = ROOT / 'review/pra-positive-tuple-instances-source-review-20261115.json'
if report_path.exists():
    previous = json.loads(report_path.read_text())
    assert previous['source_sha256'] == report['source_sha256'] and previous['request_sha256'] == report['request_sha256']
else:
    report_path.write_bytes(json_bytes(report))
print(json.dumps({k: report[k] for k in ['status','source_sha256','audit_sha256','batch','submitted','wrapper_sha256','request_sha256','frozen_statement_check']}))
print(str(report_path))