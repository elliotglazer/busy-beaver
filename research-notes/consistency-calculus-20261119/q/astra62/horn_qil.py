"""Package the entire Horn verifier in the archived QIL1 instruction language."""
from pathlib import Path
import hashlib,json
from horn_translate import *
from check_spines import build
from qil_runtime import Program, Reject, parse_program, serialize, deserialize

HERE=Path(__file__).resolve().parent
CODES={tag:i for i,tag in enumerate(ARITY)}

def nested(a,names=None):
    if isinstance(a,str):
        if a not in names:names[a]=len(names)
        return names[a]
    return [CODES[a[0]],*(nested(c,names) for c in a[1:])]

def cert_word(cert):
    rows=[[r,nested(con),*(j-1-i for i in inds)] for j,(r,con,inds) in enumerate(cert)]
    return word(rows)

def word(x):
    # Postorder unranked numerical trees, low two bits consumed first.
    ops=[]
    def enc(a):
        if type(a) is int:
            assert a>=0
            ops.append(1);ops.extend([2]*a)
        else:
            for v in a:enc(v)
            ops.append(0)
            ops.extend([3]*len(a))
    enc(x)
    p=1
    for op in reversed(ops):p=4*p+op
    return p

def main():
    grammar=[]
    for _,con,prem in RULES:
        names={}
        grammar.append([nested(a,names) for a in (con,*prem)])
    base=parse_program((HERE/'horn_matcher.qil').read_text())
    forms=base+[['data','goal',nested(Th(F))],['data','rules',grammar]]
    payload,stats=serialize(forms)
    (HERE/'horn-verifier.qilb').write_bytes(payload)
    rt=Program(deserialize(payload,stats['serialized_bits']))
    samples=[[(7,f,[i])] for i,f in enumerate(q.EQ_AXIOMS)]+[[(8,f,[i])] for i,f in enumerate(q.Q_AXIOMS)]
    samples+=[build(2,(0,1)),build(2,(1,0))]
    # Small ordinary Q prefixes cover the physical decoder, marker, and error exits.
    codes=[cert_word(compile_rows(s)) for s in samples]
    bad=[0,1,2,3,word([]),word([[]]),word([[BY_NAME['MP'],nested(Th(F)),0,0]]),
         word([[BY_NAME['K'],nested(Th(F))]]),word([[BY_NAME['K'],nested(Th(I(F,I(Z,F)))),0]])]
    step_counts=[]
    for p in codes:
        for mode,expected in ((0,1),(1,0)):
            x,r=rt.run('verify',[p,mode],limit=10000000)
            assert x==expected
            step_counts.append(r['expression_steps'])
    for p in bad:
        for mode in (0,1):
            try:
                val,_=rt.run('verify',[p,mode],limit=100000)
            except Reject: continue
            assert val==0
    result=dict(status='unrestricted Horn refutation verifier QIL1 roundtrip',
        functions=len(base),clauses=len(grammar),exact_bits=stats['serialized_bits'],
        bytes=len(payload),sha256=hashlib.sha256(payload).hexdigest(),
        previous_G_verifier_QIL1_bits=25629,valid_prefixes=len(codes),
        malformed_inputs=len(bad),max_valid_expression_steps=max(step_counts),
        input='explicit marked LSB-first Horn certificate program, not ordinary G code',
        paid='all verifier functions, full 49-clause data, startup function verify',
        unpaid='universal generator, QIL1 interpreter, literal binary table, full-B forward')
    (HERE/'horn-qil-receipt.json').write_text(json.dumps(result,indent=2))
    print(json.dumps(result))
if __name__=='__main__':main()
