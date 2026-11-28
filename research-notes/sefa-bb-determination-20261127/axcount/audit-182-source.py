import hashlib
import json
import types
import zipfile
from pathlib import Path

release = Path('../../../upstream/wlad-svennik/notes/nf-axcount-bb182')
z = zipfile.ZipFile(release / 'NF_AxCount_182_verified.zip')
base = zipfile.Path(z, 'NF_AxCount_182/')
parent = base / 'reference/NF_AxCount_183/reference/AxCount184'
raw = (base / 'machine/source.sites.json').read_bytes()
assert raw == (release / 'source.sites.json').read_bytes()
assert raw == (base / 'reference/NF_AxCount_183/machine/source.sites.json').read_bytes()
module = types.ModuleType('archived_staged_audit')
exec((parent / 'runtime/audit_staged.py').read_bytes(),module.__dict__)
older = json.loads((parent / 'machine/source.sites.json').read_bytes())
current = json.loads(raw)
perm = [1,5,2,0,6,4,3,7,8]
assert len(older)==len(current)==3397
for (path,op,arg),(newpath,newop,newarg) in zip(older,current):
    assert (path,op)==(newpath,newop)
    assert newarg==(perm[arg] if op in ('CD','CI') else arg)
assert module.graph(older)==module.graph(current)
audit = module.audit(parent/'machine',parent/'reference/NF175',parent/'reference/Ax186')
assert len(audit['ordered_rows'])==10
assert audit['ordered_rows'][1]=='Z'
assert audit['ordered_rows'][4]=='Z1AI1AABI1I1ZI1ABI1I1I'
result={'source182_sha256':hashlib.sha256(raw).hexdigest(),'site_and_edge_comparisons':3397,'old_to_new_registers':perm,'staged':audit}
print(json.dumps(result,indent=2))
