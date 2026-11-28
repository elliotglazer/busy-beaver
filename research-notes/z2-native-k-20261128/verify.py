"""Replay frozen package in a scratch copy; donors remain read-only."""
import sys,tempfile,subprocess,os,shutil,json,hashlib
from pathlib import Path
HERE=Path(__file__).resolve().parent
files=('program.json','receipt.json','projection.json','gate-receipt.json','native.tm')
def sha(blob):return hashlib.sha256(blob).hexdigest()
assert sha((HERE/'native.tm').read_bytes())=='da60c4f9a5797f8e61a1ef5f6a8cc5832f3ab2351dee253a5f3dcb0f1a831fd6'
with tempfile.TemporaryDirectory() as tmp:
    folder=Path(tmp); env=dict(os.environ,Z2_NATIVE_NOTES_ROOT=os.environ.get('Z2_NATIVE_NOTES_ROOT',str(HERE.parent)))
    for name in ('build_gate.py','check_gate.py'):
        shutil.copy2(HERE/name,folder/name)
        subprocess.run([sys.executable,'-B',str(folder/name)],check=True,env=env)
    for name in files:
        assert (folder/name).read_bytes()==(HERE/name).read_bytes(),name
print(json.dumps({"verified":list(files),"tableSha256":sha((HERE/'native.tm').read_bytes())}))
