from pathlib import Path
import hashlib,json
ROOT=Path(r'C:/Users/glaze/.codex/visualizations/2026/10/17/01a14846-7b43-7992-86f1-860f7b735194')
HERE=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def require(x,s):
    if not x:raise ValueError(s)
old=ROOT/'efa-champion-20261127'
freezes=[(old,'SHA256SUMS.json','b2940d750695269fd99f0892c2b67b27cf30eb16e12ef6bf5391190c0f857bf4'),
(old/'reduced','SHA256SUMS.json','29babcff8ea2ed2efeaf460cf1a19b746e7aef6d17f116aaf33dd21e482517a1'),
(old/'release-volume','SHA256SUMS.json','6edb3233abb85cd71b95d10f92e867a892c5a3e24f6a74d359c8ea29f27b4285'),
(old/'pra243-review','MANIFEST.json','7155455f51b816ab63eb51324ceeb267881f2e672723b168a14e3a10ed89ca47'),
(ROOT/'efa-optimizer-20261127/efa2120','SHA256SUMS.json','4958c8f8d1b41d1e78ef3115120583ba49811c366fe3de622e91b1bdba9f2114')]
preserved=[]
for folder,name,pin in freezes:
    require(sha(folder/name)==pin,'changed old manifest '+str(folder))
    data=json.loads((folder/name).read_bytes())
    for relative,record in data['files'].items():
        require(sha(folder/relative)==record['sha256'],'changed frozen file '+str(folder/relative))
    preserved.append({'path':folder.relative_to(ROOT).as_posix(),'manifest_sha256':pin,'files':len(data['files']),'all_exact':True})
require(sha(HERE/'efa1988.tm')=='8f899eca81c37f4aa19b1ce0005173cc4b54f8686ed4bb47ce747c204d2526df','machine changed')
require(sha(HERE/'efa1988.tex')=='cf77e3fba1721862bdc58781ab82dcdc2b454c963c77f2b7adc63ad77f5cc1cc','reviewed paper changed')
require(sha(HERE/'independent-review/EFA1988-REVIEW.md')=='4930982691f2418653d67c4ac8e449f4ad840a28e2a16348e9ac9abc42ba0e19','review changed')
(HERE/'preserved-freezes.json').write_text(json.dumps(preserved,indent=2)+'\n',encoding='utf8',newline='\n')
files={}
for p in sorted(HERE.rglob('*')):
    if not p.is_file() or p.name=='SHA256SUMS.json' and p.parent==HERE or '__pycache__' in p.parts or 'qa' in p.relative_to(HERE).parts:continue
    files[p.relative_to(HERE).as_posix()]={'sha256':sha(p),'bytes':p.stat().st_size}
out={'bundle':'EFA1988 ordinary EFA1 full-history proof and implementation','date':'2026-11-27',
'status':'Independent paper and finite implementation review complete; not Lean verified.',
'exclusions':['SHA256SUMS.json itself','qa/*.png visual previews','__pycache__/**'],
'files':files}
(HERE/'SHA256SUMS.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
print(json.dumps({'files':len(files),'manifest_sha256':sha(HERE/'SHA256SUMS.json'),'preserved':preserved},indent=2))
