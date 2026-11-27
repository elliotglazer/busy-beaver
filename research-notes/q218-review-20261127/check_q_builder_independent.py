"""Rebuild the immutable RAM JSON in memory, omitting only the builder's final file-write/report."""
from pathlib import Path
import hashlib,json,sys
here=Path(__file__).resolve().parent
root=here.parent/'q218-baseline-20261127'
source=root/'q_verifier_ram_builder.py'
text=source.read_text(encoding='utf-8')
marker="\n(ROOT/'q_verifier_ram.json').write_text("
assert text.count(marker)==1
body,tail=text.split(marker)
assert tail.count('\n')<=3 and '\nprint(' in tail
scope={'__file__':str(source),'__name__':'independent_builder'}
exec(compile(body,str(source),'exec'),scope)
encoded=(json.dumps(scope['spec'],separators=(',',':'))+'\r\n').encode()
gold=(root/'q_verifier_ram.json').read_bytes()
assert encoded==gold
assert hashlib.sha256(gold).hexdigest()=='28b437ca2a9a332139f7924564ebcda86b57786ba1725da0686979dd4da8dea8'
print(json.dumps({'status':'PASS','builderSha256':hashlib.sha256(source.read_bytes()).hexdigest(),'exactRamBytes':len(encoded),'scope':'read-only complete builder reconstruction; only final serialization side effect omitted'}))
