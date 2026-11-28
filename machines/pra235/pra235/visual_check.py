"""Render every candidate PDF page and save contact sheets plus exact byte pins."""
from pathlib import Path
from tempfile import TemporaryDirectory
from PIL import Image,ImageDraw
import hashlib,json,re,shutil,subprocess
root=Path(__file__).resolve().parent
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(cmd):return subprocess.run(cmd,capture_output=True,check=True).stdout
pdf=root/'pra235.pdf';qa=root/'qa';qa.mkdir(exist_ok=True)
log=(root/'pra235.log').read_text(errors='replace')
assert not re.search(r'Overfull|Underfull|Warning:',log)
with TemporaryDirectory() as path:
    tmp=Path(path);run([shutil.which('pdftoppm'),'-r','72','-gray',str(pdf),str(tmp/'page')])
    pages=sorted(tmp.glob('page-*.pgm'))
    assert 27<=len(pages)<=31,len(pages)
    bounds=[];pins=[];groups=[]
    for ix,p in enumerate(pages):
        pg=Image.open(p).convert('L')
        bbox=pg.point(lambda n:255 if n<140 else 0).getbbox()
        assert bbox and bbox[0]>=35 and bbox[2]<=pg.width-35, (p,bbox)
        bounds.append(bbox);pins.append(digest(p))
        if ix%4==0:sheet=Image.new('RGB',(900,1180),'#bebebe');draw=ImageDraw.Draw(sheet)
        thumb=pg.convert('RGB');thumb.thumbnail((438,563))
        x=7+(ix%2)*450;y=6+((ix%4)//2)*590
        sheet.paste(thumb,(x,y));draw.text((x+4,y+565),'Page '+str(ix+1),fill='black')
        if ix%4==3 or ix+1==len(pages):
            f=qa/('sheet-%02d.png'%(ix//4+1));sheet.save(f);groups.append(f.name)
result={'pages':len(pins),'tex_sha256':digest(root/'pra235.tex'),'pdf_sha256':digest(pdf),'pdf_bytes':pdf.stat().st_size,
 'log_sha256':digest(root/'pra235.log'),'layout_warnings':0,'raster_dpi':72,'page_hashes':pins,
 'ink_bounds_px':bounds,'sheets':groups}
(qa/'render-check.json').write_bytes((json.dumps(result,indent=2)+'\n').encode())
print(json.dumps({k:v for k,v in result.items()if k not in ('page_hashes','ink_bounds_px')},indent=2))
