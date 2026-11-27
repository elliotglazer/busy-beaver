from pathlib import Path
from PIL import Image,ImageChops,ImageStat
import json
x=Image.open('pdf-check/source9840-01.png').convert('RGB');y=Image.open('pdf-check/page-05.png').convert('RGB')
white=Image.new('RGB',x.size,'white');d=ImageChops.difference(x,y)
print(json.dumps({'source_bbox':ImageChops.difference(x,white).getbbox(),'volume_bbox':ImageChops.difference(y,white).getbbox(),'diff_bbox':d.getbbox(),'mean_difference':ImageStat.Stat(d).mean}))