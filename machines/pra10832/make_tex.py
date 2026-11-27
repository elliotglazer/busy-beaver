"""Assemble a standalone, version-bound TeX manuscript from the proof sections."""
from pathlib import Path
import re
ROOT=Path(__file__).resolve().parent

PRE=r'''\documentclass[11pt]{article}
\usepackage[T1]{fontenc}
\usepackage{lmodern,amsmath,amssymb,amsthm,geometry,booktabs,listings,xcolor,xurl,hyperref}
\geometry{margin=1.02in}
\hypersetup{colorlinks=true,linkcolor=black,urlcolor=blue!48!black,pdftitle={An ordinary PRA consistency machine with 10,832 states}}
\setlength{\emergencystretch}{3em}
\lstset{basicstyle=\ttfamily\footnotesize,breaklines=true,breakatwhitespace=false,columns=fullflexible,keepspaces=true,showstringspaces=false}
\newtheorem{theorem}{Theorem}
\newcommand{\PRA}{\mathrm{PRA}}
\newcommand{\Con}{\operatorname{Con}}
\title{An ordinary PRA consistency machine\\with 10,832 binary working states}
\author{Busy Beaver consistency-machine project}
\date{27 November 2026 \quad $\cdot$ \quad manuscript 1.0}
\begin{document}
\maketitle
\begin{abstract}
We give a deterministic two-symbol blank-tape Turing machine and two
primitive-recursive transformations between its flat halting histories and
ordinary first-order refutations in primitive recursive arithmetic.
The proof language includes all finite primitive-recursive function
descriptions and quantifier-free induction with arbitrary parameters.
A finite set of certificate clauses checks this syntax directly.
We give their exact coding, the simulation by a stored-rule interpreter,
the finite table checks, and the induction bounds needed inside PRA.
\end{abstract}
\begin{theorem}
Let \(M\) be the two-way binary machine whose serialized transition table is
\path{rom/ordinary-rom.tm}, SHA-256
\nolinkurl{72896f59552bebbab3c4cd90fa29486cc29a1bf53bb88d8ab81f5982bf65a95f}.
It has 10,832 graph-reachable working states and two transitions per state.
With the finite flat-history and ordinary proof predicates below,
\[
 \PRA\ \vdash\
 \neg\exists h\,\mathrm{FlatHalt}_{M}(h)
 \ \longleftrightarrow\
 \neg\exists p\,\mathrm{Prf}_{\PRA}(p,\bot).
\]
\end{theorem}
The right-hand side defines ordinary \(\Con(\PRA)\) throughout the paper.
Both variables range over all numbers of the arithmetic in which the
implication is proved. A flat history includes each individual tape write,
head move and change of control. The theorem counts the blank-tape
initializer in the working-state total.
\begin{center}
\begin{tabular}{lr}
\toprule
Construction & Working states\\
\midrule
Inlined binary-stack implementation & 435,727\\
Inlined implementation with reordered stack tracks & 431,293\\
Stored clauses with compressed startup data & 12,548\\
Stored clauses with literal startup data & 10,832\\
\bottomrule
\end{tabular}
\end{center}
'''
def esc(s):
    tab={'\\':r'\textbackslash{}','{':r'\{','}':r'\}','#':r'\#','%':r'\%','&':r'\&',
         '_':r'\_','$':r'\$','^':r'\textasciicircum{}','~':r'\textasciitilde{}',
         '<':r'\textless{}','>':r'\textgreater{}','’':"'"}
    s=s.replace('<=','≤').replace('>=','≥').replace('->','→')
    tab.update({'≤':r'\(\leq\)','≥':r'\(\geq\)','→':r'\(\to\)'})
    out=''.join(tab.get(c,c) for c in s)
    return re.sub(r'(?<![a-f0-9])([0-9a-f]{64})(?![a-f0-9])',r'\\nolinkurl{\1}',out)
def md(s):
    out=[]
    for block in s.strip().split('\n\n'):
        if block.startswith('# '):continue
        if block.startswith('## '):
            out.append(r'\section{'+esc(block[3:])+'}')
        elif block.startswith('    '):
            lines='\n'.join(x[4:] if x.startswith('    ') else x for x in block.splitlines())
            out.append('\\begin{lstlisting}\n'+lines+'\n\\end{lstlisting}')
        elif block.startswith('* '):
            out.append('\\begin{itemize}\n'+'\n'.join(r'\item '+esc(x[2:]) for x in block.splitlines())+'\n\\end{itemize}')
        else:out.append(esc(' '.join(block.splitlines())))
    return '\n\n'.join(out)+'\n'
def main():
    direct=(ROOT/'PROOF.md').read_text(encoding='utf8')
    common,direct_only=direct.split('## Script and deterministic search',1)
    more=(ROOT/'ROM-PROOF.md').read_text(encoding='utf8')
    typed=r'''
\paragraph{Binder check.}
Writing \(\uparrow A\) for capture-free shifting and \(A[t]\) for opening
slot zero, the two induction substitutions have different domains:
\[
 A[0]\ \to\ \bigl((\forall (A\to A[S(v_0)/v_0]_{\mathrm{keep}}))
           \to\forall A\bigr).
\]
On the old parameter \(v_{j+1}\), opening returns \(v_j\), while
the step substitution returns \(v_{j+1}\). Under a further binder both
fix \(v_0\), and shift the transformed image of every outer variable.
'''
    # Common PR syntax-map proof occurs in the direct section, referenced by the ROM argument.
    share=direct_only.split('## Primitive-recursive proof maps and internal base',1)[1].split('Here is also a uniform time bound',1)[0]
    controls=r'''
\section{Reproduction and checks}
Use Python 3.11 or later and Node.js with native ES modules. No network
access, nonstandard Python package, or Node dependency is required.
Run the following commands in the project directory.
\begin{lstlisting}
python -B export_rom.py
python -B syntax_controls.py
node rom/build.mjs
node rom/verify-semantics.mjs
node rom/verify-mutations.mjs
\end{lstlisting}
The two literal tables emitted by the ROM builder have five ASCII fields
per row, ordered by working state and read bit, with LF line endings.
A row gives state, read bit, write bit, direction and successor.
The full finite certificate inventory is in \path{rom/receipt.json}.
The semantic replay in \path{rom/semantic-checks.json} checks nine positive
ground certificates, rejects their truncated versions, and rejects their
use as a proof of falsity. The fixtures exercise nested binding, equality
replacement inside an arbitrary quantified formula, induction with a free
parameter, nullary composition, zero-parameter recursion, and an MP proof DAG
used under distinct free-variable permutations. One positive equality test
takes 4,632,772 stack steps and uses 71 judgement nodes. All 62 ROM records
are decoded independently of the bytecode writer. Negative controls check
changed data, transitions, and startup interfaces semantically.
\paragraph{Inputs and review scope.}
The published definition of a primitive-recursive function by composition and
primitive recursion is used as the definition of the ordinary language here;
no external proof-theoretic comparison theorem enters the argument. The
shared compiler originated in the same project's Zermelo lane. Its general
proof and finite applications for this table appear in this manuscript.
The earlier recorded coordinator review covers the finite rule grammar,
the inlined compiler, shared ROM mechanics and independent table parsing.
The exact version, any subsequent assembled-paper review, and the release
commit are recorded in the project's findings ledger. This manuscript gives
an informal arithmetized mathematical proof.
'''
    appendix=r'''
\appendix
\section{Literal clause definitions}
The following declarations specify each of the 62 clauses. A string names a
metavariable, \texttt{P} pairs two trees, and \texttt{O} is the leaf. The
first argument after a rule name is its head. The remaining arguments are
the ordered premises. The executable source uses the same declarations.
\begin{lstlisting}[language=Python]
'''
    raw=(ROOT/'rules.py').read_text(encoding='utf8').split('def variables(')[0].rstrip()
    out=PRE+md(common)+typed+'\\section{Coding and primitive-recursive syntax witnesses}\n'+md(share)+md(more)+controls+appendix+raw+'\n\\end{lstlisting}\n'
    out+='\\section{Inlined baseline}\nThe following independent implementation uses bottom-up proof scripts and interleaved stack columns. Its command language and tape frame differ from the main table. The ordinary proof syntax and certificate clauses are the same.\n'
    out+=md('## Script and deterministic search'+direct_only.split('## Primitive-recursive proof maps and internal base')[0])
    bounds=direct_only.split('Here is also a uniform time bound',1)[1]
    out+=md('Here is also a uniform time bound'+bounds)
    out+='\\end{document}\n'
    (ROOT/'pra10832.tex').write_bytes(out.encode('utf8'))
if __name__=='__main__':main()
