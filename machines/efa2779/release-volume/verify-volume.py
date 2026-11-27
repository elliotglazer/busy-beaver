import json,hashlib,logging
from pathlib import Path
from pypdf import PdfReader
from PIL import Image,ImageChops
logging.getLogger('pypdf').setLevel(logging.ERROR)
v=Path('.')
full=PdfReader('efa2779-complete.pdf');a=PdfReader('efa9840.pdf');b=PdfReader('efa2779.pdf')
normalize=lambda s:' '.join(s.split())
assert len(full.pages)==25 and len(a.pages)==15 and len(b.pages)==5
for i,p in enumerate(a.pages):assert normalize(p.extract_text())==normalize(full.pages[i+4].extract_text()),('ordinary',i)
for i,p in enumerate(b.pages):assert normalize(p.extract_text())==normalize(full.pages[i+20].extract_text()),('reduction',i)
pixel=[]
for j in range(15):
    x=Image.open(f'pdf-check/source9840-{j+1:02}.png').convert('RGB');y=Image.open(f'pdf-check/page-{j+5:02}.png').convert('RGB')
    assert x.size==y.size
    diff=ImageChops.difference(x,y);pixel.append({'source':'ordinary','page':j+1,'pixel_identical':diff.getbbox() is None})
for j in range(5):
    x=Image.open(f'pdf-check/source2779-{j+1}.png').convert('RGB');y=Image.open(f'pdf-check/page-{j+21:02}.png').convert('RGB')
    assert x.size==y.size
    diff=ImageChops.difference(x,y);pixel.append({'source':'reduction','page':j+1,'pixel_identical':diff.getbbox() is None})
report={'total_pages':25,'ordinary_pages_text_identical':15,'reduction_pages_text_identical':5,'pixel_identical_pages':sum(r['pixel_identical'] for r in pixel),'pixel_comparison':pixel}
Path('verification.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:v for k,v in report.items()if k!='pixel_comparison'}))