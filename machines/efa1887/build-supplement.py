from pathlib import Path
import re
D=Path(__file__).resolve().parent
s=(D/'TRANSFER.md').read_text()
def esc(t):
 table={'\\':r'\textbackslash{}','&':r'\&','%':r'\%','$':r'\$','#':r'\#','_':r'\_','{':r'\{','}':r'\}','~':r'\textasciitilde{}','^':r'\textasciicircum{}'}
 t=''.join(table.get(c,c) for c in t)
 t=re.sub(r'\b[0-9a-f]{64}\b',lambda m:r'\texttt{'+r'\allowbreak{}'.join(m.group()[i:i+8] for i in range(0,64,8))+'}',t)
 return t
out=[r'\documentclass[10pt]{article}',r'\usepackage[margin=0.85in]{geometry}',r'\usepackage[T1]{fontenc}',r'\usepackage{lmodern}',r'\usepackage{microtype}',r'\usepackage{hyperref}',r'\hypersetup{hidelinks,pdftitle={EFA1887: ordinary consistency and full literal histories}}',r'\setlength{\parindent}{0pt}',r'\setlength{\parskip}{0.3em}',r'\emergencystretch=2em',r'\begin{document}',r'\title{EFA1887: ordinary consistency\\and full literal histories}',r'\author{Implementation and proof supplement}',r'\date{27 November 2026}',r'\maketitle']
for block in s.split('\n\n'):
 if not block.strip():continue
 if block.startswith('# '):continue
 if block.startswith('## '):out.append(r'\section{'+esc(block[3:])+'}');continue
 if block.startswith('    '):out.append(r'\begin{quote}\small\ttfamily '+r'\\[0.3em]'.join(esc(x.strip()) for x in block.splitlines())+r'\end{quote}');continue
 out.append(esc(block.replace('\n',' '))+'\n')
out.append(r'\end{document}')
(D/'efa1887-supplement.tex').write_text('\n'.join(out),encoding='utf-8')
