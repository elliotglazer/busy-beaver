from pathlib import Path
from tempfile import TemporaryDirectory
import sys, json, hashlib
from verify import check

here=Path(__file__).resolve().parent
stem=sys.argv[1] if len(sys.argv)>1 else 'fused'
raw=json.loads((here/'fused-raw.json').read_text())
mask=(here/'fused-mask.bin').read_bytes()
record=json.loads((here/(stem+'.json')).read_text())
filename=here/(stem+'.tm')
literal=filename.read_bytes()
assert hashlib.sha256(literal).hexdigest()==record['sha256']
assert mask[0] and len(raw)==len(mask) and set(mask)=={0,1}
size=check(filename,record['map'],raw,mask)
assert size==record['size']
with TemporaryDirectory() as tmp:
    changed=Path(tmp)/'wrong.tm'
    lines=literal.decode().splitlines()
    fields=lines[0].split()
    fields[2]=str(1-int(fields[2]))
    lines[0]=' '.join(fields)
    changed.write_text('\n'.join(lines)+'\n')
    try:check(changed,record['map'],raw,mask)
    except AssertionError:pass
    else:raise AssertionError('mutated first write passed')
print(json.dumps(dict(size=size,raw=len(raw)//2,checked=sum(mask),sha256=record['sha256'],negativeControl='rejected')))
