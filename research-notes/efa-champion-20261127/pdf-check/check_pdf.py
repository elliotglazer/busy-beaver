from pathlib import Path
from PIL import Image,ImageOps,ImageDraw
import pdfplumber,json
p=Path('pdf-check')
imgs=[]
for k in range(1,16):
    im=Image.open(p/f'page-{k:02}.png').convert('RGB');im.thumbnail((340,440))
    tile=Image.new('RGB',(350,462),'#dddddd');tile.paste(im,((350-im.width)//2,18));ImageDraw.Draw(tile).text((6,3),f'Page {k}',fill='black');imgs.append(tile)
out=Image.new('RGB',(350*3,462*5),'white')
for i,im in enumerate(imgs):out.paste(im,((i%3)*350,(i//3)*462))
out.save(p/'contact.png')
with pdfplumber.open('efa9840.pdf') as pdf:
    metrics=[{'page':i+1,'chars':len(page.chars),'min_x':round(min(c['x0'] for c in page.chars),2),'max_x':round(max(c['x1'] for c in page.chars),2),'min_top':round(min(c['top'] for c in page.chars),2),'max_bottom':round(max(c['bottom'] for c in page.chars),2)} for i,page in enumerate(pdf.pages)]
(p/'layout.json').write_text(json.dumps(metrics,indent=2)+'\n',encoding='utf-8')
print(json.dumps({'pages':len(metrics),'min_x':min(x['min_x'] for x in metrics),'max_x':max(x['max_x'] for x in metrics),'max_bottom':max(x['max_bottom'] for x in metrics)}))