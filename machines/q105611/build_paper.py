"""Typeset the complete included mathematical sources, without external imports."""
from pathlib import Path
import re
ROOT=Path(__file__).resolve().parent
BT=chr(96)
MATH={'Δ':r'\Delta','Λ':r'\Lambda','Ω':r'\Omega','γ':r'\gamma','μ':r'\mu','¬':r'\neg','→':r'\to','↔':r'\leftrightarrow','∀':r'\forall','∃':r'\exists','≤':r'\le','≥':r'\ge','⊢':r'\vdash','−':'-','·':r'\cdot'}
ESC={'\\':r'\textbackslash{}','&':r'\&','%':r'\%','$':r'\$','#':r'\#','_':r'\_','{':r'\{','}':r'\}','~':r'\textasciitilde{}','^':r'\textasciicircum{}'}
def atomic(s):
 out=[]
 for c in s:
  if c in MATH:out.append('$'+MATH[c]+'$')
  elif c in ESC:out.append(ESC[c])
  elif c=='’':out.append("'")
  elif c=='§':out.append(r'\S{}')
  elif c=='í':out.append(r"\'{i}")
  elif c=='č':out.append(r'\v{c}')
  elif c=='ö':out.append(r'\"{o}')
  else:out.append(c)
 return ''.join(out)
def plain(s):
 parts=re.split(r'([A-Za-z0-9_./-]{24,})',s)
 return ''.join(r'\nolinkurl{'+t+'}' if re.fullmatch(r'[A-Za-z0-9_./-]{24,}',t) else atomic(t) for t in parts)
def tx(s):
 s=s.replace('**','')
 parts=re.split('('+BT+'[^'+BT+']+'+BT+r'|\[[^\]]+\]\([^)]+\)|[⁰¹²³⁴⁵⁶⁷⁸⁹]+|[₀₁₂₃₄₅₆₇₈₉]+)',s)
 out=[]
 for t in parts:
  if not t:continue
  if t.startswith(BT):out.append(r'\nolinkurl{'+t[1:-1]+'}')
  elif t.startswith('[') and '](' in t:
   title,url=t[1:].split('](',1);out.append(plain(title)+r' (\url{'+url[:-1]+'})')
  elif all(c in '⁰¹²³⁴⁵⁶⁷⁸⁹' for c in t):out.append('$^{'+t.translate(str.maketrans('⁰¹²³⁴⁵⁶⁷⁸⁹','0123456789'))+'}$')
  elif all(c in '₀₁₂₃₄₅₆₇₈₉' for c in t):out.append('$_{'+t.translate(str.maketrans('₀₁₂₃₄₅₆₇₈₉','0123456789'))+'}$')
  else:out.append(plain(t))
 return ''.join(out)
def markdown(path,truncate=None):
 raw=(ROOT/path).read_text(encoding='utf-8')
 if truncate:raw=raw.split(truncate)[0]
 out=[];paragraph=[];mode=None;fence=False
 def flush():
  if paragraph:out.append(tx(' '.join(paragraph))+'\n');paragraph.clear()
 def close():
  nonlocal mode
  if mode:out.append(r'\end{'+mode+'}\n');mode=None
 for line in raw.splitlines():
  if line.startswith('# '):continue
  if line.startswith(BT*3):flush();close();fence=not fence;continue
  if not line.strip():flush();close();continue
  if line.startswith('##'):
   flush();close();level='subsection' if line.startswith('## ') else 'subsubsection';out.append('\\'+level+'{'+tx(line.lstrip('# ').strip())+'}\n');continue
  if fence or line.startswith('    '):
   flush();close();content=line.strip()
   if re.fullmatch(r'[0-9a-f]{64}\.?',content):content=BT+content+BT
   out.append(r'\begin{quote}\small\ttfamily\raggedright '+tx(content)+r'\end{quote}'+'\n');continue
  m=re.match(r'^[-*] (.*)',line);n=re.match(r'^\d+\. (.*)',line)
  if m or n:
   flush();want='itemize' if m else 'enumerate'
   if mode!=want:close();mode=want;out.append(r'\begin{'+mode+'}\n')
   out.append(r'\item '+tx((m or n).group(1))+'\n');continue
  if mode:close()
  paragraph.append(line)
 flush();close();return '\n'.join(out)
parts=[(r'Generic segmented computation predicate and proof\label{sec:sh}','q218-interface-20261127/SEGMENTED-CIRCUIT-HALTING.md',None),('Concrete ordinary verifier and binary phase proof','q218-baseline-20261127/Q-ORDINARY-SEARCH-PROOF-v1.md',None),('Definitive production cutpoints and circuit binding','q218-interface-20261127/PRODUCTION-Q-SEGMENTED-BINDING.md',None),('Identification of the two cutpoint conventions','q218-baseline-20261127/Q105611-SEGMENTED-BINDING.md',None),('Uniform physical-row circuit construction','q218-interface-20261127/UNIFORM-PHYSICAL-PHASE-CIRCUIT.md',None),('Raw binary stack compiler lemma','z-champion-20261127/research/HEADER-PROOF.md','## Exhaustive finite glue'),('Final independent acceptance and exact scope','q218-review-20261127/Q105611-INDEPENDENT-REVIEW.md',None)]
out=[(ROOT/'paper-intro.tex').read_text(encoding='utf-8')]
for title,path,end in parts:
 out.append(r'\section{'+title+'}\n')
 out.append(r'\noindent\textit{Included source: }\nolinkurl{'+path+'}.\n')
 if 'HEADER-PROOF' in path:out.append('This historical excerpt supplies the generic physical representation and shift/return argument. Its Z-specific finite instance is not a calibration dependency. The new Q instance is separately reconstructed and checked in this packet.\n')
 out.append(markdown(path,end))
out.append(r'\section{Packet verification and historical findings}'+'\n')
out.append(r"""The complete file inventory is \path{MANIFEST.json}. Its hashes bind the paper,
table, ordinary checker, circuit predicate, compiler, tests, metadata and reviews.
Run \texttt{python reproduce.py} for read-only verification and
\texttt{python reproduce.py --full} for the longer physical and positive
stack-machine tests. These use local files and standard Python/Node libraries.
Rebuild the paper with \texttt{python build\_paper.py} and two runs of
\texttt{pdflatex -interaction=nonstopmode -halt-on-error q105611-b-sh.tex}.

A final hash audit caught a late completion of an earlier aborted write that
had restored an obsolete compiler draft in the research workspace. The
already copied packet preserved the reviewed compiler hash. The rejected
draft was retained separately, the exact reviewed source was restored, and
the independent RAM-to-VM, raw-table, metadata and blank-start reconstruction
was rerun successfully. No frozen table, theorem target or accepted compiler
bytes changed. See \path{FINDINGS.md}.

No accepting ordinary Q refutation or accepting diagram was printed.
Positive test prefixes exercise the logical rules in an explicitly
instrumented test copy. The production machine halts only on literal False.
\end{document}
""")
(ROOT/'q105611-b-sh.tex').write_text('\n'.join(out),encoding='utf-8',newline='\n')
print('wrote complete TeX',len(''.join(out)),'characters')
