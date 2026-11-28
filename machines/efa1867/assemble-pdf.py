from pathlib import Path
from pypdf import PdfReader,PdfWriter
inputs=[Path('efa1867-transfer.pdf'),Path('../efa1887/efa1887-supplement.pdf'),Path('../efa1887/reviewed1922/efa1922-complete.pdf')]
pages=[len(PdfReader(f).pages) for f in inputs]
out=PdfWriter()
for f in inputs: out.append(f,import_outline=False)
out.write('efa1867.pdf')
final=PdfReader('efa1867.pdf')
assert len(final.pages)==sum(pages)
assert '1,867' in final.pages[0].extract_text()
print('Complete PDF sections:', pages, 'Total:',len(final.pages))

