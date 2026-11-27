from pathlib import Path
import hashlib,json
HERE=Path(__file__).resolve().parent;ROOT=HERE.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
predecessor=ROOT/'efa1988-20261127'
freezes=[(ROOT/x['path'],'MANIFEST.json' if 'pra243-review' in x['path'] else 'SHA256SUMS.json',x['manifest_sha256']) for x in json.loads((predecessor/'preserved-freezes.json').read_text())]
freezes += [(predecessor,'SHA256SUMS.json','dfd51e3f8b4c781926aad96bd6f63b1f65c356653582b1bd0f498abf2887c525'),(ROOT/'efa-z1637-review-20261127','MANIFEST.json','27c1c52a00740c0e7d04dd4f1e2ca0c8e02fbbbc17742f1ae9ecf14eea85c315'),(ROOT/'efa-z1637-final-binding-20261127','MANIFEST.json','800890222bd3c390d4f9381c7136991a1ca95ff8581f86cce4325303635cc26e')]
preserved=[]
for folder,name,pin in freezes:
 assert sha(folder/name)==pin,folder
 data=json.loads((folder/name).read_text())
 for relative,record in data['files'].items():assert sha(folder/relative)==record['sha256'],folder/relative
 preserved.append({'path':folder.relative_to(ROOT).as_posix(),'manifest_sha256':pin,'files':len(data['files']),'all_exact':True})
assert sha(HERE/'efa1922.tm')=='e9de5aaa6217c1b21e9153453be2c3ec2ca777e1cb9c03b1700b140bd45fc6bf'
assert sha(HERE/'efa1922.tex')=='88445ac8fe3c074ca3bd5842a59e5ca6365239599c18c15b5ed6fee413411174'
assert sha(HERE/'independent-review/EFA1922-REVIEW.md')=='f140172c8988819dbe78fc70a1bc2285edd9528682652f23f81d2b2ac4763122'
assert sha(HERE/'source/spec.json')=='68c9ea5307d243d81dd75496945ecfb73a73f3da39a35e46d0b09d7ecd690eaf'
(HERE/'preserved-freezes.json').write_text(json.dumps(preserved,indent=2)+'\n',encoding='utf8',newline='\n')
files={}
for p in sorted(HERE.rglob('*')):
 if not p.is_file() or p.name=='SHA256SUMS.json' and p.parent==HERE or '__pycache__' in p.parts or 'qa' in p.relative_to(HERE).parts:continue
 files[p.relative_to(HERE).as_posix()]={'sha256':sha(p),'bytes':p.stat().st_size}
out={'bundle':'EFA1922 ordinary EFA1 full-history proof and implementation','date':'2026-11-27','status':'Independent paper review and separate complete literal replay passed; not Lean verified.','exclusions':['SHA256SUMS.json itself','qa/*.png visual previews','__pycache__/**'],'files':files}
(HERE/'SHA256SUMS.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
print(json.dumps({'files':len(files),'manifest_sha256':sha(HERE/'SHA256SUMS.json'),'paper_sha256':sha(HERE/'efa1922.tex'),'pdf_sha256':sha(HERE/'efa1922.pdf'),'volume_sha256':sha(HERE/'efa1922-complete.pdf'),'preserved':preserved},indent=2))