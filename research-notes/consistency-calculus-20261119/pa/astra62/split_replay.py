from pathlib import Path
import hashlib
import json
import sys
import argparse

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from return_pop_probe import verify,e
from search_decoder import read

def blank(table):
    q=74
    h=0
    ones=set()
    for i in range(58154):
        if q==254:
            return ('halt',i)
        w,d,q=table[q,int(h in ones)]
        if w:ones.add(h)
        else:ones.discard(h)
        h+=d
    return q,h,sorted(ones)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--one',action='store_true')
    stem='split-one' if parser.parse_args().one else 'split'
    path=HERE/(stem+'-alloc-32/candidate.native.tm')
    table=read(path)
    sites=json.loads((HERE/(stem+'-gate.sites.json')).read_text())
    out={'states':len(table)//2,'native_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
         'match_blank_full_frame_at_58154':blank(table)==blank(e.T),
         'primitive_replay':verify(table,sites)}
    (HERE/(stem+'-replay.json')).write_text(json.dumps(out,indent=2)+'\n')
    print(out)
