"""Fetch only small C0 compiler references. Archives stay in memory, never on disk."""
from pathlib import Path
from io import BytesIO
import urllib.request,zipfile,json,hashlib
root=Path(__file__).parent/'c0-reference';root.mkdir(exist_ok=True)
url='https://github.com/wlad-svennik/notes/releases/download/c0-198-2026-11-11/C0_198_verified_checkpoint_2026-11-11.zip'
raw=urllib.request.urlopen(url).read(60_000_001)
assert len(raw)<=60_000_000
z=zipfile.ZipFile(BytesIO(raw));prefix='C0_198_verified_checkpoint_2026-11-11/'
selected=['README.txt','replay.py','research/admission198/reconstruct_source.py',
 'research/admission198/reconstructed_source.sites.json',
 'research/decoder_agent/input_language.txt','research/decoder_agent/input.txt',
 'research/decoder_agent/replayed198/final198/source.sites.json',
 'research/ground_agent/PROOF_SUPPORT_README.md',
 'research/ground_agent/proof_dependencies/target211_correctness/source/check_source_contracts.py']
records=[]
for rel in selected:
 name=prefix+rel
 if name not in z.namelist():continue
 blob=z.read(name);assert len(blob)<2_000_000
 dest=root/rel;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(blob)
 records.append(dict(path=rel,bytes=len(blob),sha256=hashlib.sha256(blob).hexdigest()))
# Identify small generator/source files in the nested dependency, without extracting them yet.
nested=zipfile.ZipFile(BytesIO(z.read(prefix+'dependencies/C0_round6_pairing_and_detector_checkpoint_2026-11-11.zip')))
candidates=[dict(path=i.filename,bytes=i.file_size) for i in nested.infolist() if i.filename.endswith('.py') and any(s in i.filename.lower() for s in ('source','compile','emit','generate','contract','build','ground'))]
manifest=dict(url=url,archive_sha256=hashlib.sha256(raw).hexdigest(),extracted=records,nested_candidates=candidates)
(root/'fetch.json').write_text(json.dumps(manifest,indent=2)+'\n',encoding='utf-8')
print(json.dumps(dict(extracted=records,nested_candidates=candidates[:70]),indent=2))
