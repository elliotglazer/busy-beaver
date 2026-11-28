"""Verify the archived literal tables, clock lower bounds, and packet hashes."""
import argparse
import gzip
import hashlib
import importlib.util
import json
import re
import zipfile
from pathlib import Path

PACKET = Path(__file__).resolve().parents[1]
ARCHIVES = [
    ("nf-bb173/NF173_Portable_Verification.zip", "/machine/traces.gz", "NF", 3932),
    ("nf-axcount-bb182/NF_AxCount_182_verified.zip", "/machine/traces.gz", "NF+AxCount", 4485),
    ("nf-cs-bb197/NFCS_197_Certificate_2026-11-24.zip", "/rotated-traces.gz", "NF+CS", 5750),
]

def digest(data):
    return hashlib.sha256(data).hexdigest()

def inspect_clock_vectors(clocks):
    if any(not row or type(row[0]) is not int or row[0] <= 0 or
           any(type(x) is not int or x < 0 for x in row[1:]) for row in clocks):
        raise ValueError("invalid affine duration")
    return {"cases": len(clocks), "minimum_constant": min(c[0] for c in clocks),
            "maximum_constant": max(c[0] for c in clocks),
            "maximum_coefficient": max(max(c[1:]) for c in clocks)}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout",type=Path)
    args=parser.parse_args()
    package=json.loads((PACKET/"SHA256SUMS.json").read_bytes())
    files={p.relative_to(PACKET).as_posix() for p in PACKET.rglob("*") if p.is_file()}
    unlisted=files - set(package) - {"SHA256SUMS.json"}
    if unlisted:
        raise SystemExit(f"Unlisted release files: {sorted(unlisted)}")
    papers=json.loads((PACKET/"review/papers.json").read_bytes())
    paths=[row["manuscript"] for row in papers]
    if len(paths)!=len(set(paths)) or len(paths)!=13:
        raise SystemExit("Wrong number of active manuscripts")
    for name in paths:
        if name+".tex" not in package or name+".pdf" not in package:
            raise SystemExit(f"Missing TeX/PDF pair: {name}")
        if not (PACKET/(name+".pdf")).read_bytes().startswith(b"%PDF-"):
            raise SystemExit(f"Invalid PDF header: {name}")
    for name, wanted in package.items():
        if digest((PACKET/name).read_bytes()) != wanted:
            raise SystemExit(f"File hash mismatch: {name}")
    specs=importlib.util.spec_from_file_location("table_checker",PACKET/"review/check_tables.py")
    checker=importlib.util.module_from_spec(specs)
    specs.loader.exec_module(checker)
    rows=json.loads((PACKET/"review/table-bindings.json").read_bytes())
    expected={entry["theory"]:entry for entry in rows}
    if len(expected)!=len(rows) or set(expected)!={entry[0] for entry in checker.TABLES}:
        raise SystemExit("Machine inventory disagrees with checker")
    if {r["machine"] for r in papers[1:]} | {"C0 direct"} != set(expected):
        raise SystemExit("Machine inventory disagrees with manuscripts")
    for label,count,file,start in checker.TABLES:
        d=(args.checkout/file).read_bytes()
        r=checker.inspect(d,count,start)
        if expected[label]["path"]!=file or digest(d)!=expected[label]["sha256"] or any(v!=expected[label][k] for k,v in r.items()):
            raise SystemExit(f"Table mismatch: {label}")
        for manuscript in PACKET.rglob("*.md"):
            for named in re.findall(digest(d)[:8]+r"[a-fA-F0-9]{6,70}",manuscript.read_text(encoding="utf-8-sig")):
                if not digest(d).startswith(named.lower()):
                    raise SystemExit(f"Incorrect table digest in {manuscript.name}: {named}")
    for sample in ([[0,1]], [[1,-1]]):
        try:
            inspect_clock_vectors(sample)
        except ValueError:
            continue
        raise SystemExit("Invalid clock passed")
    for file, suffix, name, count in ARCHIVES:
        with zipfile.ZipFile(args.checkout/"upstream/wlad-svennik/notes"/file) as z:
            paths=[p for p in z.namelist() if p.endswith(suffix) and "/reference/" not in p]
            if len(paths)!=1:
                raise SystemExit(f"Ambiguous phase source: {paths}")
            d=json.loads(gzip.decompress(z.read(paths[0])))
        if d.get("table",d.get("table_sha256"))!=expected[name]["sha256"] or len(d["traces"])!=count:
            raise SystemExit(f"Wrong table or phase count: {name}")
        print(name,inspect_clock_vectors([r["clock"] for r in d["traces"]]))
    print(f"{len(rows)} literal tables and {len(papers)} TeX/PDF pairs, {len(package)} packet entries verified.")

if __name__=="__main__":
    main()
