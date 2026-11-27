"""Bind the complete local evidentiary archive; preserve separate root-review provenance."""
from pathlib import Path
import gzip,hashlib,json,shutil
root=Path(__file__).resolve().parent
rev=root.parent/'direct-theory-review-20261127'
def info(p):
    b=p.read_bytes()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def write(p,obj):
    p.write_bytes((json.dumps(obj,indent=2)+'\n').encode())
def main():
    (root/'baselines').mkdir(exist_ok=True)
    for n in ['ordinary-baseline','ordinary-layout']:
        p=root/(n+'.tm')
        out=root/'baselines'/(n+'.tm.gz')
        data=p.read_bytes()
        with out.open('wb') as f:
            with gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0,compresslevel=9) as g:g.write(data)
        assert gzip.decompress(out.read_bytes())==data
    assert info(root/'ordinary-baseline.tm')==info(root/'ordinary-reduced.tm')==info(root/'ordinary-reduced-fast.tm')
    copies=['ROOT-REVIEW-v1.md','SOURCE-PINS-v1.json','ROOT-MATH-COMPOSITION-REVIEW-v2.md','SOURCE-PINS-v2.json',
            'isolated-reproductions.json','literal-table-review-v2.json','check_literal_tables_v2.py',
            'pra-rom-reproduction/input-pins.json','pra-rom-reproduction/receipt.json']
    controls=rev/'pra-rom-controls-v2'
    assert controls.exists()
    copies += [str(p.relative_to(rev)).replace('\\','/') for p in controls.glob('*.json')]
    for n in copies:
        p=rev/n;q=root/'review'/n;q.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(p,q);assert info(p)==info(q)
    names=['PROJECT.md','FINDINGS.md','APPLICATIONS.md','INVENTORY.md','PROOF.md','ROM-PROOF.md',
           'pra10832.tex','pra10832.pdf','pra10832.log','pdf-qa.json','make_tex.py','pdf_qa.py','freeze.py',
           'rules.py','stack_program.py','build.py','verify.py','layout.py','export_rom.py','syntax_controls.py',
           'build.json','checks.json','layout.json']
    names += [str(p.relative_to(root)).replace('\\','/') for d in ['rom','baselines','review','research'] for p in (root/d).rglob('*') if p.is_file()]
    files={n:info(root/n) for n in sorted(set(names))}
    manifest={'scope':'Local tracked-author-verification release 1.0, remote commit and tag assigned by coordinator',
        'theorem':'PRA proves nonhalting of rom/ordinary-rom.tm iff ordinary Con(PRA)',
        'blank_machine':{'symbols':2,'initial':0,'halt':10832,'working_states':10832,'rows':21664},
        'formal_kernel':'not claimed','historical_pra243':'outside theorem',
        'protocol':'elliotglazer/protocols@9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md',
        'table_sha256':files['rom/ordinary-rom.tm']['sha256'],'tex_sha256':files['pra10832.tex']['sha256'],
        'pdf_sha256':files['pra10832.pdf']['sha256'],'files':files,
        'uncompressed_generated_baselines':{n:info(root/n) for n in ['ordinary-baseline.tm','ordinary-reduced.tm','ordinary-reduced-fast.tm','ordinary-layout.tm']},
        'baseline_transport':'The three copies with 435727 states are byte identical. baselines/ordinary-baseline.tm.gz reproduces each. baselines/ordinary-layout.tm.gz reproduces the reordered table.'}
    write(root/'MANIFEST.json',manifest)
    print(json.dumps({'manifest':info(root/'MANIFEST.json'),'files':len(files),'pins':{n:files[n] for n in ['PROJECT.md','FINDINGS.md','APPLICATIONS.md','pra10832.tex','pra10832.pdf','pdf-qa.json','rom/ordinary-rom.tm']}}))
if __name__=='__main__':main()
