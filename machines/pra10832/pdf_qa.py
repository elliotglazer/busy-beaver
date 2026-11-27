"""Recompile once to populate PDF bookmarks; compare all 13 pages pixel-for-pixel."""
import hashlib,json,re,subprocess,tempfile,shutil
from pathlib import Path
root=Path(__file__).resolve().parent
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def render(base):
    prefix=base/'p'
    subprocess.run([shutil.which('pdftoppm'),'-r','72','-gray',str(root/'pra10832.pdf'),str(prefix)],check=True)
    pages=sorted(base.glob('p-*.pgm'))
    assert len(pages)==13
    return [digest(p) for p in pages]
with tempfile.TemporaryDirectory() as raw:
    t=Path(raw)
    a=t/'a';b=t/'b';a.mkdir();b.mkdir()
    initial=digest(root/'pra10832.pdf');before=render(a)
    log=subprocess.run([shutil.which('pdflatex'),'-interaction=nonstopmode','-halt-on-error','pra10832.tex'],cwd=root,capture_output=True)
    assert log.returncode==0,log.stdout[-1500:]
    after=render(b)
    assert before==after
    output=(root/'pra10832.log').read_text(errors='replace')
    assert not re.search(r'Overfull|Underfull|Warning:',output)
    result={'tex_sha256':digest(root/'pra10832.tex'),'original_visually_reviewed_pdf':initial,
            'final_pdf_sha256':digest(root/'pra10832.pdf'),'pdf_bytes':(root/'pra10832.pdf').stat().st_size,
            'pages':len(before),'render_dpi':72,'all_pages_pixel_identical':True,'page_raster_sha256':after,
            'log_sha256':digest(root/'pra10832.log'),'layout_warnings':0}
    (root/'pdf-qa.json').write_bytes((json.dumps(result,indent=2)+'\n').encode())
    print(result['final_pdf_sha256'],result['pdf_bytes'])
