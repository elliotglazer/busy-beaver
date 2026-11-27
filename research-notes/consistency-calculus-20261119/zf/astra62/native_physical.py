from pathlib import Path
import json
root=Path(__file__).resolve().parent
def check(stem):
    code=(root/'implicit_physical.py').read_text(encoding='utf-8-sig').replace("stem='ax-implicit-mp'",f"stem={stem!r}")
    a=code.index("baseNames=");b=code.index("def parse_table")
    code=code[:a]+"""names={int(k):v for k,v in meta['native_to_dense'].items()}
lit=(old/'baseline/ProofSources/M207/Literal.lean').read_text()
inverse=json.loads(re.search(r'def inverseTable : List Nat := (\\[[^\\n]+\\])',lit)[1])
labels=[q for q in range(210) if q not in (126,178)]
dense2native={v:(inverse[labels.index(k)] if k<=209 else 1000+k) for k,v in names.items()}
"""+code[b:]
    code=code.replace('exec(code)','exec(code.split("(R/(stem+\'-interior.json\'))")[0])').replace('print(runtime)',"print(stem,runtime['status'],runtime['cases_checked'],runtime['expected_cases'],runtime['interior_entries'],runtime['oracle_mismatches'])")
    exec(compile(code,'physical','exec'),{'__file__':str(root/'implicit_physical.py')})
if __name__=='__main__':
    for p in sorted(root.glob('global-reader-*.tm')):check(p.stem)

