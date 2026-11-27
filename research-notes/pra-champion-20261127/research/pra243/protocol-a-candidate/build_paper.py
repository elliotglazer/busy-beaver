"""Build the self-contained PRA243 candidate TeX from its local project proofs."""
from pathlib import Path
import re
ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT.parents[1]
DEST=Path(__file__).resolve().parent
def get(p):return p.read_text(encoding='utf8').strip()
def esc(s):
    tab={'\\':r'\textbackslash{}','{':r'\{','}':r'\}','#':r'\#','%':r'\%','&':r'\&','_':r'\_','$':r'\$','^':r'\textasciicircum{}','~':r'\textasciitilde{}','<':r'\textless{}','>':r'\textgreater{}','‘':"'",'’':"'",'–':'--'}
    s=s.replace('<=','≤').replace('>=','≥').replace('->','→')
    tab.update({'≤':r'\(\leq\)','≥':r'\(\geq\)','→':r'\(\to\)'})
    tokens=re.split(r'([a-f0-9]{64}|[A-Za-z0-9_-]+\.(?:py|json|md|cjs|lean|txt))',s)
    return ''.join((r'\nolinkurl{'+t+'}') if i%2 else ''.join(tab.get(c,c)+(r'\allowbreak{}' if c in ',=' else '') for c in t) for i,t in enumerate(tokens))
def md(s):
    blocks=[]
    for block in re.split(r'\n\s*\n',s.strip()):
        lines=block.rstrip().splitlines()
        if not lines:continue
        first=lines[0]
        if first.startswith('# '):continue
        if first.startswith('## '):blocks.append(r'\subsection{'+esc(first[3:])+'}');lines=lines[1:]
        if not lines:continue
        if all(not x.strip() or x.startswith('    ') for x in lines):
            lines=[x[4:] if x.startswith('    ') else x for x in lines]
            blocks.append('\\begin{lstlisting}\n'+'\n'.join(lines)+'\n\\end{lstlisting}');continue
        if all(x.startswith('* ') for x in lines):
            blocks.append('\\begin{itemize}\n'+'\n'.join(r'\item '+esc(x[2:])for x in lines)+'\n\\end{itemize}');continue
        t=' '.join(l.strip()for l in lines)
        t=t.replace('**','').replace('*inserted in the output calculus*','inserted in the output calculus')
        blocks.append(esc(t))
    return '\n\n'.join(blocks)+'\n'
def sec(t,s):return r'\section{'+t+'}\n'+md(s)
def main():
    pre=r'''\documentclass[11pt]{article}
\usepackage[T1]{fontenc}
\usepackage{lmodern,amsmath,amssymb,amsthm,geometry,booktabs,listings,xcolor,xurl,hyperref}
\geometry{margin=1.04in}
\hypersetup{colorlinks=true,linkcolor=black,urlcolor=blue!45!black,pdftitle={A 243-state ordinary PRA consistency machine}}
\setlength{\emergencystretch}{4em}
\raggedright
\setlength{\parindent}{1.2em}
\lstset{basicstyle=\ttfamily\footnotesize,breaklines=true,breakatwhitespace=true,columns=fullflexible,keepspaces=true,showstringspaces=false}
\newtheorem{theorem}{Theorem}
\title{A 243-state ordinary PRA consistency machine}
\author{Busy Beaver consistency-machine project}
\date{27 November 2026\quad$\cdot$\quad research candidate 0.1}
\begin{document}
\maketitle
\begin{abstract}
An existing integer-register proof search compiles to 243 binary working
states. We give proof-producing reductions, formalizable in primitive
recursive arithmetic, between ordinary first-order PRA refutations and
flat halting computations of its literal table. The forward map uses
finite first-order cut reduction, an equational induction witness and
eleven numerical Horn axioms. The reverse map tracks actual Horn
derivations through the searcher's raw numeric stack and interprets them
as ordinary proofs. The receipt covers all 3,954 register instructions,
5,117 physical dispatch cases and the 128,704-step initialization.
This manuscript is submitted for independent mathematical review.
\end{abstract}
\begin{theorem}
Let \(M\) have bi-infinite binary tape, blank symbol zero, initial head
at the origin and initial state zero. Its table is \path{native/machine.tm},
SHA-256 \nolinkurl{1a6dfa35fc90332e7044f9f524ec2711928eb9f65aae6d4f06b2bf3d5f2d532d}.
States zero through 242 are working states, and 243 is its halt.
For the ordinary first-order proof predicate and flat transition checker
defined below,
\[
\mathrm{PRA}\ \vdash\
\neg\exists h\,\mathrm{FlatHalt}_{M}(h)
\ \longleftrightarrow\
\neg\exists p\,\mathrm{Prf}_{\mathrm{PRA}}(p,\bot).
\]
\end{theorem}
A five-field literal row gives the working state, read bit, write bit,
left or right unit move, and successor. All 486 working rows are defined.
The right-hand sentence is ordinary syntactic consistency.
The proof constructs primitive-recursive functions \(f,g\) with
\(\mathrm{Prf}_{\mathrm{PRA}}(p,\bot)\Rightarrow\mathrm{FlatHalt}_{M}(f(p))\)
and \(\mathrm{FlatHalt}_{M}(h)\Rightarrow\mathrm{Prf}_{\mathrm{PRA}}(g(h),\bot)\)
inside PRA. Their inputs include the entire finite certificate.
'''
    ordinary=get(BASE/'PROOF.md').split('## The finite certificate clauses')[0].split('## The arithmetic and its proof predicate')[1].strip()
    ordinary+=r'''

For definiteness code binary word b0,...,b(k-1) by 2^k+sum_i b_i 2^i. A list is a leading unary length terminated by zero, followed by the length-prefixed bit fields of its entries; natural numbers use their minimal low-bit-first binary word (zero may be empty). Tagged term/formula/proof trees use fixed distinct natural tags with lists of fields in their displayed order, and ordinary proof lines with backward indices are a length-prefixed list. Raw Cantor proof-search integers later in the paper retain their own explicitly given pairing. A signed coordinate is its sign and magnitude, canonicalizing zero. A flat certificate consists of a time t, and exactly t+1 configurations giving state, signed head and binary tape vector on [-t,t], with the outside fixed zero. The first configuration is blank at state 0 and head 0, each adjacent pair obeys one literal row with every untouched cell equal, and the final control is halt. Checking these predicates, including well-formed length fields, is primitive recursive by bounded scans. Padded binary tapes can be recoded from the history at its eventual time, or by emitting the history at a supplied simulation bound then truncating and recoding its used prefix. Terms occurring under binders use the capture-free shift/substitution recursion. For a free variable j under d binders, the variables below d are fixed and the transformed free image of j-d is shifted by d; this is applied recursively to terms and formulas. At MP copy the same context assignment to both children. Every translated proof checks its line formulas and the original term/function arities.'''
    out=pre+sec('Ordinary proof and flat history codes',ordinary)
    fol=get(BASE/'research/HERBRAND-PRA.md').split('**Claim.**',1)[1].split('To apply this to H12')[0]
    adapters=get(ROOT/'HERBRAND-ADAPTERS.md').split('Use negation normal form',1)[1]
    out+=sec('Ground instances from unrestricted first-order proofs','An auxiliary extraction lemma. '+fol.strip())+sec('Logical templates and occurrence labels','Use negation normal form'+adapters)
    eq=get(ROOT/'ORDINARY-TO-EQUATIONS.md').split('## Syntax and elementary proof constructors',1)[1]
    eq=eq.replace('The remaining map from the equation calculus into the numerical eleven-schema Horn proof is addressed separately.','The next section supplies the map into the eleven numerical Horn schemas.').replace('in HERBRAND-PRA.md','in the two preceding sections')
    out+=sec('From ordinary refutations to equations',eq)
    horn=get(ROOT/'EQUATIONS-H11-ORDINARY.md')
    horn=re.sub(r'For comparison with independently replayable finite templates,.*?computational checks on the displayed argument\.\n','',horn,flags=re.S)
    horn=horn.replace('in ORDINARY-TO-EQUATIONS.md','in the preceding section').replace('from PRA243-WITNESS-EXTRACTION.md','constructed in the annotated-stack section below')
    out+=sec('Equational proofs and numerical Horn derivations',horn)
    commands=get(ROOT/'COMMANDS.md')
    out+=sec('Registers, commands and numerical proofs',commands)
    anno=get(BASE/'research/PRA243-WITNESS-EXTRACTION.md').split('Write p(a,b)',1)[1].split('For the forward scheduler witness')[0]
    out+=sec('Extracting a Horn proof from the accepting command','Write p(a,b)'+anno)
    flat=get(ROOT/'FLAT-TIME.md').split('## Register loop costs',1)[1]
    flat=flat.replace("The precise complete zipper endpoints for all four routines are those in pra243-runtime-leaf-source.txt, checked against the frozen 44-row set and the additional 198/0 row.","The exact zipper endpoints, with l the untouched finite left tape and U the complete file, are zc(sk(r),l,plain(U)) to zl(markExit(r),l,mark(r,U)); zc(64,l,mark(r,U)) to zl(40,l,plain(incr(r,U) ++ [1])); zc(0,l,mark(r,U)) to zl(97,l,plain(U)) on zero, and to zl(40,1::l,plain(decr(r,U))) on positive. Here markExit(0)=1 and markExit(r)=3 otherwise. All these transitions use the 45 literal rows included in the independent checker.").replace("The finite-state connectors may also be read directly from the frozen Native.lean register proof at SHA 2fbb5571c45dabec1f4d2218cc0ab0f90491ac14ec01f1804a8df34a35450f8c, which splits the file as prefix ++ [v] ++ suffix.","Writing U as A ++ V with exactly nine initial entries in A and V nonempty, every step changes only the selected member of A and appends a final 1 precisely on increment. Thus even after arbitrarily many instructions the original spare list V is preserved, followed by one new spare per increment. This follows by induction on the prefix of the finite effect list.")
    flat=flat.replace('It does not yet identify that predicate with ordinary PRA reflexively.','Composing these translations with the preceding proof maps establishes the two witness implications in Theorem 1. Contraposition in each direction proves the stated equivalence.')
    out+=sec('Literal time bounds and proof in PRA',flat)
    out+=r'''
\section{Finite bindings and reproduction}
Run the following from the candidate's \path{research/pra243} directory.
The Python checks use the standard library and run with assertions enabled.
\begin{lstlisting}
python -B check_seeds.py
node register_check.cjs
python -B literal_check.py
python -B negative_controls.py
\end{lstlisting}
The equational checker validates all 822 rows in the four proof templates
and rejects the wrong endpoint for the equality mask. The register checker
derives successors from the actual paths, requires unique nonoverlapping
row coverage, and computes the symbolic emitter result over arbitrary
inputs. It rejects a changed guard destination and a wrong symbolic copy.
The physical checker reads the dense and sparse literal tables and source
paths, verifies the bijective relabeling, checks the 45 file-engine rows,
then follows the actual single symbolic step, with the affine scans and
file routines proved above, to the stated next frame or halt. No sampled
file cutoff appears in these dispatch claims. Its six negative controls
change the frame width, positive/zero gap, or increment/decrement effects.
Redirecting the sole accepting row to its own working control in both conjugate tables preserves their syntactic match but causes the literal CH contract to fail. The 5,117 cases consist of 2,326 decrement branches, 1,626 increments,
1,084 continues, 80 breaks and one halt. The maximum symbolic length
is 533. The run-word span constant $D$ in the displayed literal time bound can be taken as 86, from its maximum over every intermediate state. The canonical dispatch summary has SHA-256
\nolinkurl{d204420af52c78e10ef434b0d2fdd9b3e3ebef493646e290d625baf03785dd2c}.
The startup is checked from the entirely blank tape, including its full
finite spare suffix. The sparse-label table has hash
\nolinkurl{eafd9711fb2b8d4e281e10e3d738f56d303d970200c61e6618028baf759cb14d}
and the source sites have hash
\nolinkurl{6d2d4d39ebfee6996ddc8a37c01748b3f27720a5f5c8ca229d146d888112ed6c}.
The transition source and the historical table originate in the project's
PRA243 experiment. The definitions of ordinary PRA are the same as in the
PRA10832 project manuscript. All proof-theoretic, register and tape
transfers used here have been restated in this manuscript; the hashes fix
the finite applications. The proof does not invoke a published cut
elimination or equational-conservativity theorem. Independent review of the
combined 243-state argument is pending. The project ledgers record
versioned commitments and any subsequent review.
\end{document}
'''
    (DEST/'pra243.tex').write_bytes(out.encode('utf8'))
if __name__=='__main__':main()
