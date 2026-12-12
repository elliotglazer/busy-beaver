"""Combined replay, row checks and mutation tests. Python 3.10 or later."""

from collections import Counter
from hashlib import sha256
import contextlib
import io
import json
from pathlib import Path
import sys

import arithmetic
import basis
import certificate
import check_certificate

if not __debug__:
    raise RuntimeError("Run without -O")

def forward_rows(s):
    # Test arbitrary H, including H changing when the witness is inserted.
    # Width two, four possible output columns, 2^8 truth tables.
    g=arithmetic.structural(s)
    L=g[1][2][2][1][2]
    P=g[1][2][2][2][1]
    ncase=0
    for truth in range(256):
        H=lambda j,out: bool((truth>>(2*out+j))&1)
        r=lambda j: all(H(j,o) for o in range(4))
        for old in range(4):
            for saved in range(2):
                out=old if r(saved) else old | (1<<saved)
                for j in range(2):
                    for c in (False,True):
                        x=not bool(old&(1<<j))
                        y=not bool(out&(1<<j))
                        atoms={('M','h','d'):x,('M','c','d'):y,
                               ('Q','c','h'):r(j),('M','h','h'):True,
                               ('M','d','d'):True,'h':H(j,out),'c':c}
                        def val(t):
                            if t in atoms:return atoms[t]
                            assert t[0]=='I'
                            return not val(t[1]) or val(t[2])
                        assert val(L)
                        if saved==j and not c:assert val(P)
                        ncase+=1
    # H(v_c,v_d) is v_d in v_c. No choice of output realizes simultaneous
    # point and upper requirements if the upper test uses H instead of [c]H.
    for y in (False,True):
        x=True
        h=not y
        assert not ((not y or h) and (not x or not h or y))
    return ncase

def rejects(fn,*args):
    try:
        fn(*args)
    except (ValueError,AssertionError,KeyError,IndexError):
        return
    raise AssertionError("an invalid mutation was accepted")

def mutations(r):
    reject=[]
    def bad(name,**kwargs):
        rejects(check_certificate.verify,dict(r,**kwargs))
        reject.append(name)
    rows=r['steps']
    def at(tag):
        return next(k for k,(_,s) in enumerate(rows) if s[0]==tag)
    def alter(k,step):
        out=rows[:]
        out[k]=(rows[k][0],step)
        return out
    i=at('G')
    _,c,d,h=rows[i][1]
    bad('G with c=h',steps=alter(i,('G',c,d,c)))
    bad('G with invalid d',steps=alter(i,('G',c,-1,h)))
    i=at('B')
    _,c,d,h=rows[i][1]
    bad('changed B parameter',steps=alter(i,('B',c,d,0 if h else 1)))
    bad('unjustified falsum',steps=[*rows,(1,('P',))])
    goal=r['goals']['adjunction']
    k=next(k for k,(f,_) in enumerate(rows) if f==goal)
    bad('assumed adjunction',steps=alter(k,('hyp',)))
    bad('missing adjunction proof',steps=rows[:k]+rows[k+1:])
    bad('missing goal',goals={a:b for a,b in r['goals'].items() if a!='adjunction'})
    bad('duplicated control',names=[r['names'][1],*r['names'][1:]])
    bad('stale DAG boundary',terms=[*r['terms'],('Q',1,len(r['terms']))])
    # Replace the upper guard by raw H. Preserve the gate skeleton and point.
    wrong=arithmetic.sample.replace('HACi','H',1)
    rejects(arithmetic.sufficiency,wrong)
    reject.append('unboxed upper witness')
    bad('different matrix word',word=wrong)
    return reject

def replay(s):
    report={'word_sha256':sha256(s.encode('ascii')).hexdigest(),
            'word_length':len(s),
            'forward_rows':forward_rows(s),
            'numerical':arithmetic.report(s),
            'basis':basis.report()}
    with contextlib.redirect_stdout(io.StringIO()):
        r=certificate.record(s)
    data=json.dumps(r,separators=(',',':')).encode('ascii')+b'\n'
    report['canonical_proof_sha256']=sha256(data).hexdigest()
    report['derivation']=check_certificate.verify(json.loads(data))
    report['rules']=dict(Counter(rule[0] for _,rule in r['steps']))
    report['mutations_rejected']=mutations(r)
    return report

if __name__=='__main__':
    file=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('gate147.txt')
    out=replay(file.read_text().strip())
    data=json.dumps(out,indent=2)+'\n'
    if len(sys.argv)>2:Path(sys.argv[2]).write_bytes(data.encode('ascii'))
    print(data,end='')
