"""Check the author-approved champion drafts without changing their bytes.
This is a statement/quarantine check, not a theorem or axiom audit.
"""
from pathlib import Path
import hashlib, importlib.util, json, re

ROOT = Path(__file__).resolve().parent.parent
PARSER = Path('C:/Users/glaze/.codex/skills/lean-orchestrator/scripts/check_frozen_anchors.py')
spec = importlib.util.spec_from_file_location('anchor_lexer', PARSER)
lexer = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lexer)
sha = lambda raw: hashlib.sha256(raw).hexdigest()

def validate(manifest, files):
    errors = []
    guard = lexer.Guard(ROOT)
    project = manifest['project_root']
    anchors = {a['path']: a for a in manifest['anchors']}
    forbidden_imports = {a['module'] for a in anchors.values()}
    providers = {a['provider_module']: a for a in anchors.values()}
    for item in manifest['definitions'] + manifest['anchors']:
        expected = item.get('sha256', item.get('full_file_sha256'))
        raw = files.get(item['path'])
        if raw is None or sha(raw) != expected:
            errors.append('source identity: '+item['path'])
    for path, raw in files.items():
        if not path.startswith(project+'/') or not path.endswith('.lean'):
            continue
        text = raw.decode('utf-8')
        code = guard.code_mask(text)
        if not lexer.has_module_header(text):
            errors.append('module header: '+path)
        bad = re.findall(r'\b(?:sorry|admit|sorryAx)\b', code)
        if path in anchors:
            a = anchors[path]
            decls = guard.declarations(text)
            if len(decls) != 1 or decls[0][1] != 'theorem' or decls[0][3] != a['export'] or decls[0][0] == 'private':
                errors.append('declaration identity: '+path)
            if a['state'] != 'DRAFT_SORRY' or bad != ['sorry']:
                errors.append('draft body: '+path)
            if a['provider_module'] in lexer.IMPORT.findall(code):
                errors.append('draft provider imported before sealing: '+path)
        elif bad:
            errors.append('unregistered placeholder: '+path)
        if any(k in ('axiom','constant') for _,k,_,_ in guard.declarations(text)):
            errors.append('custom axiom: '+path)
        for imported in lexer.IMPORT.findall(code):
            if imported in forbidden_imports:
                errors.append('draft anchor import: '+path+' -> '+imported)
            if imported in providers and path != providers[imported]['provider_path']:
                errors.append('quarantined provider import: '+path+' -> '+imported)
    return errors

if __name__ == '__main__':
    manifest = json.loads((ROOT/'targets/champions-manifest.json').read_text())
    assert sha((ROOT/manifest['review_path']).read_bytes()) == manifest['review_sha256']
    project = ROOT/manifest['project_root']
    files = {str(p.relative_to(ROOT)).replace('\\','/'): p.read_bytes() for p in project.rglob('*.lean')}
    errors = validate(manifest, files)
    if errors:
        raise SystemExit('\n'.join(errors))
    control = dict(files)
    path = manifest['anchors'][0]['path']
    control[path] = control[path].replace(b':= by',b':= Classical.choice (by')
    assert validate(manifest, control), 'statement mutation escaped'
    control = dict(files)
    control[manifest['project_root']+'/Mutation.lean'] = ('module\npublic import '+manifest['anchors'][0]['module']+'\n').encode()
    assert validate(manifest, control), 'quarantine mutation escaped'
    control = dict(files)
    control[manifest['project_root']+'/Mutation.lean'] = b'module\npublic theorem bad : False := by sorry\n'
    assert validate(manifest, control), 'unregistered draft escaped'
    print(json.dumps({'status':'PASS','draft_anchors':len(manifest['anchors']),'definitions':len(manifest['definitions']),'unregistered_sorries':0,'draft_import_violations':0,'negative_controls':3,'scope':'approved exact bytes and quarantine only'}))
