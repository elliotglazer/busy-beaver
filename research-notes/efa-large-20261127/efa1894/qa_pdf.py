from pathlib import Path
import json,hashlib,subprocess,re,logging
logging.getLogger("pypdf").setLevel(logging.ERROR)
from pypdf import PdfReader
from PIL import Image,ImageOps,ImageDraw
import pdfplumber
HERE=Path(__file__).resolve().parent
TOOLS=Path(r'C:/Program Files/WindowsApps/OpenAI.CodexPrimaryRuntime.v26-1123-915-0_26.1123.915.0_x64__3k8sg7r9htsxt/dependencies')
QA=HERE/'qa'; QA.mkdir(exist_ok=True)
add=PdfReader(HERE/'efa1922.pdf'); volume=PdfReader(HERE/'efa1922-complete.pdf'); old=PdfReader(HERE/'ordinary-proof/efa9840.pdf')
norm=lambda t: re.sub(r'\s+','',t or '')
vs=[norm(p.extract_text()) for p in volume.pages]
matches={}
for key,doc in [('ordinary',old),('addendum',add)]:
    ts=[norm(p.extract_text()) for p in doc.pages]
    starts=[i for i in range(len(vs)-len(ts)+1) if vs[i:i+len(ts)]==ts]
    if len(starts)!=1: raise ValueError((key,'embedded pages not identical',starts))
    matches[key]={'start_page':starts[0]+1,'page_count':len(ts),'all_extracted_text_identical':True}
bounds=[]
with pdfplumber.open(HERE/'efa1922.pdf') as pdf:
    for i,p in enumerate(pdf.pages):
        chars=p.chars
        box=[min(c['x0'] for c in chars),min(c['top'] for c in chars),max(c['x1'] for c in chars),max(c['bottom'] for c in chars)]
        if box[0]<8 or box[1]<8 or box[2]>p.width-8 or box[3]>p.height-8: raise ValueError(('page clipping',i,box))
        bounds.append({'page':i+1,'chars':len(chars),'box':box})
subprocess.run([str(TOOLS/'native/poppler/Library/bin/pdftoppm.exe'),'-png','-scale-to','1400',str(HERE/'efa1922.pdf'),str(QA/'addendum')],check=True,capture_output=True)
images=[]
for p in sorted(QA.glob('addendum-*.png')):
    im=Image.open(p).convert('RGB'); im.thumbnail((460,650))
    frame=Image.new('RGB',(480,690),'#dddddd');frame.paste(im,((480-im.width)//2,25))
    ImageDraw.Draw(frame).text((12,665),p.stem,fill='black');images.append(frame)
cols=3; rows=(len(images)+cols-1)//cols
contact=Image.new('RGB',(cols*480,rows*690),'white')
for i,im in enumerate(images):contact.paste(im,((i%cols)*480,(i//cols)*690))
contact.save(QA/'contact.png')
report={'addendum_pages':len(add.pages),'volume_pages':len(volume.pages),'embedded':matches,'page_bounds':bounds,
        'pdf_sha256':hashlib.sha256((HERE/'efa1922.pdf').read_bytes()).hexdigest(),
        'complete_pdf_sha256':hashlib.sha256((HERE/'efa1922-complete.pdf').read_bytes()).hexdigest(),
        'contact_sheet':'qa/contact.png'}
(HERE/'pdf-qa.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8',newline='\n')
print(json.dumps(report,indent=2))
