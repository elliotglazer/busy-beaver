from pathlib import Path
import argparse,subprocess,hashlib,json,logging
logging.getLogger('pypdf').setLevel(logging.ERROR)
from pypdf import PdfReader
from PIL import Image,ImageDraw
ap=argparse.ArgumentParser()
for key in ['pdf','out','pdftoppm']:ap.add_argument('--'+key,required=True)
a=ap.parse_args();pdf=Path(a.pdf).resolve();out=Path(a.out).resolve();out.mkdir(parents=True,exist_ok=True)
pages=len(PdfReader(pdf).pages)
subprocess.run([a.pdftoppm,'-png','-scale-to','1600',str(pdf),str(out/'page')],check=True,capture_output=True)
images=sorted(out.glob('page-*.png'),key=lambda p:int(p.stem.split('-')[-1]))
assert len(images)==pages
sheets=[]
for start in range(0,pages,4):
 sheet=Image.new('RGB',(1200,1740),'#dddddd')
 for i,path in enumerate(images[start:start+4]):
  im=Image.open(path).convert('RGB');im.thumbnail((580,820))
  x=(i%2)*600+(600-im.width)//2;y=(i//2)*870+20
  sheet.paste(im,(x,y));ImageDraw.Draw(sheet).text(((i%2)*600+20,(i//2)*870+845),'Page '+str(start+i+1),fill='black')
 name='sheet-'+str(start//4+1)+'.png';sheet.save(out/name);sheets.append(name)
report={'pdf':str(pdf),'pdf_sha256':hashlib.sha256(pdf.read_bytes()).hexdigest(),'pages':pages,'rendered_all_pages':True,'sheets':sheets,'visual_review':'pending'}
(out/'render.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps(report),flush=True)
