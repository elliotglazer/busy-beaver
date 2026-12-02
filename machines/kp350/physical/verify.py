"""Rebuild the pinned KP350 table and verify its native source links."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
EXPECTED = "c556dd77c88f99e1a28b834ca1973fbf7ab15da861036cdc965c6b36ba13dd04"

def hash_bytes(data):
    return hashlib.sha256(data).hexdigest()

def main():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, help="write the regenerated literal machine here")
    args = parser.parse_args()
    hashes = json.loads((ROOT / "SHA256SUMS.json").read_bytes())
    for filename, digest in hashes.items():
        assert hash_bytes((ROOT / filename).read_bytes()) == digest, filename

    sys.dont_write_bytecode = True
    source = ROOT / "source"
    sys.path.insert(0, str(source / "native"))
    sys.path.insert(0, str(source))
    import native_kp as n
    from short_gate import term
    from build import I, DEC, halt
    from link_audit350 import audit
    assert halt == 192
    n.gate, clauses = term(0, False)
    n.gateword = n.assemble(n.gate)
    assert len(clauses) == 14
    gram = importlib.util.spec_from_file_location("physical_grammar", source / "native-grammar.py")
    module = importlib.util.module_from_spec(gram)
    gram.loader.exec_module(module)
    module.configure(n, 27)

    raw, events, _ = n.compile_two(0)
    links = audit(n, events)
    windows, used = n.replay(raw, events)
    steps = n.blank(raw)
    covered = n.live_arms(raw, used, steps)
    assert (len(events), windows, steps, len(covered)) == (7152, 16258, 44269, 731)
    kernel = set(I + DEC + [79, 96, 111, 118, 124, 125, 134, 117, 129])
    assert all((q,b) in covered and raw[q,b] == n.donor_table[q,b] for q in kernel for b in (0,1))

    evidence = ROOT / "evidence"
    numbering = sorted({q for q,b in raw})
    index = {q:i for i,q in enumerate(numbering)}
    assert numbering[0] == 0 and len(numbering) == 433 and halt not in index
    N = len(numbering)
    packed = []
    mask = bytearray()
    for q in numbering:
        for b in (0,1):
            mask.append(int((q,b) in covered))
            if (q,b) in raw:
                w, move, dst = raw[q,b]
                packed.append(4*(N if dst==halt else index[dst]) + 2*(move==1) + w)
            else:
                assert (q,b) not in covered
                packed.append(4*index[q]+2+b)
    assert json.loads((evidence/"raw.json").read_bytes())==packed
    assert bytes(mask)==(evidence/"mask.bin").read_bytes()

    witness = json.loads((evidence/"fold.json").read_bytes())
    size = witness["size"]
    assert size==350 and witness["sha256"]==EXPECTED
    project = {q:witness["map"][i] for i,q in enumerate(numbering) if witness["map"][i]>=0}
    assert set(project.values())==set(range(size)) and project[0]==0
    project[halt]=size
    final={}
    for q,b in covered:
        w,m,j=raw[q,b]
        key=project[q],b
        output=w,m,project[j]
        assert final.setdefault(key,output)==output
    for q in range(size):
        for b in (0,1):
            final.setdefault((q,b),(b,1,q))
    data="".join(f"{q} {b} {w} {'R' if m==1 else 'L'} {dst}\n" for (q,b),(w,m,dst) in sorted(final.items())).encode("ascii")
    assert data==(ROOT/"kp350.tm").read_bytes() and hash_bytes(data)==EXPECTED
    assert len(final)==700 and sum(dst==350 for w,m,dst in final.values())==1
    n.squares(raw,final,project,covered)
    control,head,tape=n.startup(raw,steps)
    assert (control,head,len(tape))==(157,-121,186)
    assert n.startup(final,steps)==(project[control],head,tape)
    bad=dict(final)
    w,m,j=bad[0,0]
    bad[0,0]=1-w,m,j
    try:
        n.squares(raw,bad,project,covered)
    except AssertionError:
        pass
    else:
        raise AssertionError("Changed startup write was accepted")
    if args.output:
        args.output.write_bytes(data)
    print(json.dumps({"states":size,"machineSHA256":EXPECTED,"windows":windows,
                      "coveredTransitionSquares":len(covered),"registerKernelControls":len(kernel),
                      "blankStartupMoves":steps,"graftAudit":links},indent=2))

if __name__ == "__main__":
    main()

