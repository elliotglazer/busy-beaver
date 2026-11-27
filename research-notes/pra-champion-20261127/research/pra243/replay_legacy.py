"""Replay historical read-only checkers and capture only their generated receipts.
The code is locally trusted project evidence. No legacy file is written.
"""
import hashlib,json,os,sys,runpy,collections
from pathlib import Path
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
root=here.parents[2]/'busy-beaver-release'/'research-notes'/'k215-optimization'
assert root.is_dir(),root
old=Path('C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization')
out=here/'replays';out.mkdir(exist_ok=True)
original_write_bytes=Path.write_bytes
original_write_text=Path.write_text
original_read_bytes=Path.read_bytes
original_read_text=Path.read_text
target=sys.argv[1]
checks={
 'literal':'review/check-pra243-literal-runtime-independent.py',
 'relabel':'lanes/pra-lean/check-pra243-runtime-leaf.py',
 'source':'lanes/pra-lean/check-pra243-ax-producer.py',
 'commands':'lanes/pra-lean/check-pra243-command-bindings.py',
}
script=root/checks[target]
code=original_read_text(script,encoding='utf8').replace(old.as_posix(),root.as_posix())
mapped={}
def redirected(p):
    v=p.resolve()
    if not(v.is_relative_to(root) or v.is_relative_to(old)):raise AssertionError(str(v))
    if v.suffix!='.json':raise AssertionError(str(v))
    new=out/(target+'-'+v.name);mapped[v]=new
    return new
def wb(self,data):return original_write_bytes(redirected(self),data)
def wt(self,data,*args,**kw):return original_write_text(redirected(self),data,*args,**kw)
def rb(self):return original_read_bytes(mapped.get(self.resolve(),self))
def rt(self,*args,**kw):return original_read_text(mapped.get(self.resolve(),self),*args,**kw)
Path.write_bytes=wb;Path.write_text=wt;Path.read_bytes=rb;Path.read_text=rt
sys.path.insert(0,str(script.parent))
exec(compile(code,str(script),'exec'),{'__file__':str(script),'__name__':'__main__'})
Path.write_bytes=original_write_bytes;Path.write_text=original_write_text;Path.read_bytes=original_read_bytes;Path.read_text=original_read_text
pin={'checker':checks[target],'historical_source_sha256':hashlib.sha256(script.read_bytes()).hexdigest(),
     'archival_root_redirected':True,'new_receipts':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in mapped.values()}}
(out/(target+'-pins.json')).write_text(json.dumps(pin,indent=2)+'\n',encoding='utf8')
