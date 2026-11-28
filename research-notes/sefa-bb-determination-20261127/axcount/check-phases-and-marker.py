import contextlib
import gzip
import hashlib
import io
import json
import zipfile
from pathlib import Path

def check_clocks(path, domain_count, literal):
    archive=zipfile.ZipFile(path)
    filename=next(n for n in archive.namelist() if n.endswith('/machine/traces.gz'))
    data=json.loads(gzip.decompress(archive.read(filename)))
    assert data['table']==literal
    clocks=[row['clock'] for row in data['traces']]
    assert len(clocks)==domain_count and all(len(clock)==12 for clock in clocks)
    assert all(clock[0]>0 and all(v>=0 for v in clock[1:]) for clock in clocks)
    return {'domains':len(clocks),'constant_range':[min(c[0] for c in clocks),max(c[0] for c in clocks)],
            'variable_range':[min(v for c in clocks for v in c[1:]),max(v for c in clocks for v in c[1:])]}
root=Path('../../../upstream/wlad-svennik/notes')
ax=root/'nf-axcount-bb182/NF_AxCount_182_verified.zip'
pure=root/'nf-bb173/NF173_Portable_Verification.zip'
result={'ax182':check_clocks(ax,4485,'d99fe0163acc608b1bed679e9c72a941bd05d37c285e6db0a12cb111eca25e7b'),
        'nf173':check_clocks(pure,3932,'ca0c0924b4f4008b19fd2b63f5c07b244c4573ad338dcd5b8267cf2e7a02990a')}
with zipfile.ZipFile(ax) as z:
    marker=z.read(next(n for n in z.namelist() if n.endswith('/marker_certificate.py')))
    result['marker_sha256']=hashlib.sha256(marker).hexdigest()
    log=io.StringIO()
    with contextlib.redirect_stdout(log):exec(compile(marker,'archived-marker','exec'),{'__name__':'__main__'})
    result['marker_output']=log.getvalue().splitlines()
print(json.dumps(result,indent=2))
