"""Independent bounded tests of the explicit scan formula; no sibling writes."""
from pathlib import Path
from itertools import product
import ast,json,hashlib
ROOT=Path(__file__).resolve().parents[3]
source=ROOT/'lanes/logical-basis/bb195-metatheory/bounded-scan-arithmetic.py'
raw=source.read_bytes();assert hashlib.sha256(raw).hexdigest()=='5abcdfa8fcf11b18e0b7c6ccbbce846bfd9a8b5c352719fc26227e9dda23a6aa'
module=ast.parse(raw);env={}
exec(compile(ast.Module(body=[n for n in module.body if isinstance(n,ast.FunctionDef) and n.name!='main'],type_ignores=[]),str(source),'exec'),env)
def p2(n):return n>0 and all(n%d!=0 or d==1 or d%2==0 for d in range(1,n+1))
def position(r,p):return p2(p) and any(p==1+(r-1)*k for k in range(p+1))
radix_checks=0
for r in (4,8,16,64):
    ps=[p for p in range(1,257) if position(r,p)]
    for p in ps:
        if p>1:
            assert p%r==0 and position(r,p//r)
            k=(p-1)//(r-1);q=p//r
            assert k>=q and q==1+(r-1)*(k-q)
        for q in ps:
            if p<q:assert r*p<=q
        radix_checks+=1
choices=[((1,0,0,0,0,0),None)]+[((env['qcode'](1,v),3,0,0,99,0),v) for v in range(3)]
scans=rows=0
for length in range(4):
    for selection in product(choices,repeat=length):
        frames=[f for f,v in selection];labels=[v for f,v in selection]
        for a,b in product(range(3),repeat=2):
            args=list(env['build'](frames,a,b));C,S,B,P,ell,aa,bb,m=args
            # Vary unused main header fields while leaving its frame section fixed.
            args[0]+= (B-1)*B+ (B-2)*B**2+1*B**3
            assert env['check'](*args)
            for i in range(length+1):
                row=env['record'](S,(B**6)**i,B)
                active=[j for j,v in enumerate(labels[:i]) if v is not None]
                last=lambda v:max([j+1 for j in active if labels[j]==v],default=0)
                assert row==(i,len(active),last(a),last(b),0,0)
                rows+=1
            # Out-of-range name is a legal unmatched scan parameter.
            fresh_args=list(env['build'](frames,B+1,B+2))
            fresh_args[5]=2*fresh_args[2]
            fresh_args[6]=2*fresh_args[2]+1
            assert env['check'](*fresh_args)
            scans+=1
result={'status':'INDEPENDENT_BOUNDED_SCAN_CHECK_PASS','literal_radix_positions_checked':radix_checks,'scans':scans,'rows':rows,'scope':'Finite diagnostics of formula arithmetic and record extraction only; no kernel proof or total trace existence.'}
Path(__file__).with_name('bounded-scan-independent-check.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
