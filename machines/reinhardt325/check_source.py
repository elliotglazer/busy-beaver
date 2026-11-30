"""Compare the literal R325 and released R332 gates. Python standard library only.

Run python check_source.py from the release. Optional positional arguments
override the two local inputs and the sibling R332 directory.
A certificate may use (term, word) or (gate, emitter) field names.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import runpy

NEW = "a1f89754cc5442a7fbf7cf5a5b4a76a1f3c3ed0c5cee3d8ad12ec334994f6a17"
OLD = "488604e8719bef9fc0d95be9c2618552f40817b1d19554108963f96430704373"
SRC = "20f2233adcf8af3b5384a4fc89607d57e05f8292ed98c44df3296e3c6311f464"
WORD = "31410db6bcb3234ac24a4d15f53a68bc6ff584660386e797a92c5fe4b00e9274"
PARENT_CERT = "b77d70f8f5b20996ac9def2cd12ece1b3cce348d39a51c7e1cfa40ccdfa04fa2"
PARENT_CHECKER = "f3e6d1abeecbea47a446de4a1b309e5a8914556921ac20e17d075e80b1314d60"


def digest(data):
    return sha256(data).hexdigest()


def canonical(value):
    return json.dumps(value, separators=(",",":")).encode()


def check(table, cert, r332):
    raw = table.read_bytes()
    assert digest(raw)==NEW and len(raw.splitlines())==650
    assert digest((r332/"machine.tm").read_bytes())==OLD
    parent_raw=(r332/"physical-certificate.json").read_bytes()
    assert digest(parent_raw)==PARENT_CERT
    old=json.loads(parent_raw)
    source=json.loads(cert.read_bytes())
    gate=source.get("term",source.get("gate"))
    word=source.get("word",source.get("emitter"))
    assert digest(canonical(gate))==SRC and digest(canonical(word))==WORD
    assert len(word)==529 and len(old["emitter"])==527
    imp=lambda a,b:["I",a,b]
    box=lambda x,a:["Q",a,x]
    mem=lambda a,b:["M",a,b]
    eq=lambda a,b:["E",a,b]
    neg=lambda a:imp(a,1)
    p="A"
    prog=box(3,imp(box(p,imp(eq(3,p),box(3,imp(mem(3,p),p)))),p))
    hit=imp(prog,p)
    before=neg(box(1,box(3,imp(mem(0,1),imp(eq(3,3),imp(mem(1,3),neg(hit)))))))
    after=neg(box(1,box(3,imp(mem(2,1),imp(mem(1,3),imp(eq(3,3),neg(hit)))))))
    replaced=[]
    def substitute(x):
        if x==before:
            replaced.append(1)
            return after
        return [substitute(e) for e in x] if isinstance(x,list) else x
    assert substitute(old["gate"])==gate and len(replaced)==1
    checker=r332/"physical.py"
    assert digest(checker.read_bytes())==PARENT_CHECKER
    verify_word=runpy.run_path(str(checker))["check_word"]
    verify_word(old["gate"],old["emitter"])
    verify_word(gate,word)
    return {"states":325,"tableSHA256":NEW,"gateSHA256":SRC,"emitterSHA256":WORD,
            "operations":529,"movementClauseReplacements":len(replaced)}


if __name__=="__main__":
    if not __debug__:raise RuntimeError("Run without Python -O")
    cli=argparse.ArgumentParser(description=__doc__)
    here=Path(__file__).resolve().parent
    for key,default in (("table",here/"machine.tm"),
                        ("certificate",here/"source-and-covered.json"),
                        ("r332",here.parent/"reinhardt332")):
        cli.add_argument(key,type=Path,nargs='?',default=default)
    args=cli.parse_args()
    print(json.dumps(check(args.table,args.certificate,args.r332),indent=2))

