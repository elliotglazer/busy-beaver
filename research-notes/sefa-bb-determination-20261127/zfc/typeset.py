from pathlib import Path
import re
base=Path(__file__).resolve().parent
src=(base/'SEFA-ZFC192.md').read_text(encoding='utf-8-sig')
gl={'¬':r'\neg','·':r'\cdot','Σ':r'\Sigma','ρ':r'\rho','φ':r'\varphi','ω':r'\omega','₁':r'{}_{1}','→':r'\to','↔':r'\leftrightarrow','∀':r'\forall','∃':r'\exists','∅':r'\emptyset','∈':r'\in','∧':r'\wedge','≤':r'\leq','⊆':r'\subseteq','⊢':r'\vdash','⊥':r'\bot','□':r'\Box'}
esc={'_':r'\_','&':r'\&','%':r'\%','#':r'\#','{':r'\{','}':r'\}','^':r'\textasciicircum{}','§':r'\S{}','–':'--','ö':r'\"o'}
def simple(x):
    r=''.join((r'\ensuremath{'+gl[c]+'}') if c in gl else esc.get(c,c) for c in x)
    return re.sub(r'\*([^*]+)\*',r'\\emph{\1}',r)
def render(x):
    parts=re.split(r'(\[[^\]]+\]\(https?://[^)]+\))',x); out=[]
    for p in parts:
        m=re.fullmatch(r'\[([^\]]+)\]\(([^)]+)\)',p)
        out.append((r'\href{'+m[2]+'}{'+simple(m[1])+'}') if m else simple(p))
    return ''.join(out)
tex=[r"""\documentclass[11pt]{article}
\usepackage[T1]{fontenc}
\usepackage{amsmath,amssymb}
\usepackage[margin=1in]{geometry}
\usepackage[colorlinks=true,urlcolor=blue]{hyperref}
\setlength{\emergencystretch}{4em}
\raggedbottom
\title{Ordinary ZFC Consistency and Proofs of a Numerical Value of $BB(192)$}
\date{27 November 2026\\Corrected working paper}
\author{}
\begin{document}\maketitle"""]
for l in src.splitlines()[1:]:
    if l.startswith('## '): tex.append(r'\section*{'+render(l[3:])+'}')
    elif l.startswith('* '): tex.append(r'\noindent '+render(l[2:])+r'\par\smallskip')
    elif l.startswith('    S '): tex.append(r'\[S\vdash\operatorname{Con}(\mathrm{ZFC})\ \longleftrightarrow\ \neg D.\]')
    else: tex.append(render(l))
tex.append(r'\end{document}')
(base/'SEFA-ZFC192.tex').write_text('\n'.join(tex),encoding='utf8')
