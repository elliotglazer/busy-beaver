"""Negative finite-binding checks using changed input artifacts in isolated directories."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json, shutil, subprocess, sys
here=Path(__file__).resolve().parent
def edit(p,old,new):
    data=p.read_bytes()
    assert data.count(old)==1
    p.write_bytes(data.replace(old,new))
with TemporaryDirectory() as tmp:
    test=Path(tmp)
    shutil.copyfile(here/'literal_check.py',test/'literal_check.py')
    shutil.copytree(here/'native',test/'native')
    # Conjugate BOTH inputs. Row equality, reachability, all 45 box checks and parse still pass.
    edit(test/'native/machine.tm',b'63 1 1 R 243',b'63 1 1 R 63')
    edit(test/'native/machine.native.tm',b'68 1 1 R 254',b'68 1 1 R 68')
    run=subprocess.run([sys.executable,'-B',str(test/'literal_check.py')],capture_output=True,text=True)
    assert run.returncode!=0 and 'in coeff' in run.stderr and 'assert br and br[0]==j' in run.stderr,run.stderr
    diag='execution entered the marked-decrement file operation with no decrement branch annotation'
print(json.dumps({'halt_row_redirect_both_tables':'rejected by symbolic execution','diagnostic':diag}))
