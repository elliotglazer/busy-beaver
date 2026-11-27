from pathlib import Path
import hashlib,json,shutil
ROOT=Path(r'C:/Users/glaze/.codex/visualizations/2026/10/17/01a14846-7b43-7992-86f1-860f7b735194')
HERE=Path(__file__).resolve().parent
old=ROOT/'efa-champion-20261127'
target=HERE/'ordinary-proof'; target.mkdir(exist_ok=True)
for name in ['efa9840.tex','efa9840.pdf','clauses.tex','rules.py','export_rom.py','fixtures.py','SHA256SUMS.json']:
    shutil.copyfile(old/name,target/name)
provenance={'ordinary_specification_sha256':hashlib.sha256((HERE/'source/spec.json').read_bytes()).hexdigest(),
 'ordinary_proof_files':{name:hashlib.sha256((target/name).read_bytes()).hexdigest() for name in ['efa9840.tex','efa9840.pdf','clauses.tex','rules.py','export_rom.py','fixtures.py','SHA256SUMS.json']},
 'published_baseline':{'tag':'efa9840-efa-v1.0','commit':'180d3135023ff7c37a17a0c6690cbe4a75209190'},
 'published_predecessor':{'tag':'efa2779-efa-v2.0','commit':'5463bdfc17dba7cebfc8059d7d7452245518e24e'},
 'new_table':'efa2120.tm','new_table_sha256':hashlib.sha256((HERE/'efa2120.tm').read_bytes()).hexdigest(),
 'independent_physical_source':'independent-review/physical.mjs',
 'independent_physical_receipt':'independent-review/efa-physical.json',
 'local_physical_replay':'verify-physical.mjs',
 'note':'Old source files are byte-identical. New compiler has a flat token provider and exposes entry labels for testing; no raw-tree ROM opcode is present.'}
(HERE/'PROVENANCE.json').write_text(json.dumps(provenance,indent=2)+'\n',encoding='utf8',newline='\n')
p=HERE/'efa2120.tex'; s=p.read_text(encoding='utf8')
s=s.replace(r'\hypersetup{hidelinks}',r'\hypersetup{hidelinks}\emergencystretch=1em')
p.write_text(s,encoding='utf8',newline='\n')
wrapper=r'''\documentclass[11pt]{article}
\usepackage[a4paper,margin=24mm]{geometry}
\usepackage{amsmath,amssymb,pdfpages,hyperref,xurl}
\hypersetup{hidelinks}\emergencystretch=1em
\title{EFA2120: complete proof volume}
\author{Ordinary EFA consistency and full literal machine histories}
\date{27 November 2026}
\begin{document}\maketitle
\noindent The final machine has 2,120 working states, two tape symbols,
blank input, start control 0 and terminal control 2120. Its literal table is
\nolinkurl{efa2120.tm}, SHA256
\begin{center}\small
\nolinkurl{40411067e94a80ab8884fb3d3ea31005d4af41bfa2fc4820d422beeb651547ab}.
\end{center}
The theorem of this volume is
\[
 \mathsf{EFA}_1\vdash
 \operatorname{Con}(\mathsf{EFA}_1)\ \longleftrightarrow\
 \neg\exists h\,\operatorname{HaltHist}_{\mathsf{EFA2120}}(h).
\]
The theory and ordinary first-order proof predicate are defined in Part I.
The final machine and its 12-bit-control, full-rectangle history convention
are defined in Part II. A history prints every tape row and head position.
It is not a compressed trace.

Part I is the entire pinned EFA9840 manuscript with its 61-clause appendix.
The current proof uses its ordinary syntax, proof-to-clause and
clause-to-proof maps, and their elementary bounds. Its old physical
compiler, state count and time constants do not define the final machine.
Part II supplies the new parameter-pool compiler, complete restoration
argument, binary implementation, 2,120-state projection and the final
elementary full-history bounds. The source clause specification is unchanged.

The logical comparison is a written proof with independent finite replay
checks. It is not a Lean formalization. The manifest binds both complete
manuscripts, all runnable compiler inputs and the exact literal table.
The ten ordinary-EFA certificate fixtures and separate parameter/suffix
checks passed. An independent simulator checked the 4,308 covered raw
rows and the full projection to all 2,120 working classes.

\clearpage
\section*{Part I: the pinned ordinary EFA construction}
The next 15 pages reproduce the original ordinary EFA proof verbatim.
Their printed old machine number is historical. Use the final machine
and history encoding of Part II in the theorem on the preceding page.
\includepdf[pages=-,pagecommand={\thispagestyle{empty}}]{ordinary-proof/efa9840.pdf}
\clearpage
\section*{Part II: the EFA2120 implementation}
The following complete addendum proves the shared-parameter-pool
implementation, finite projection, and EFA-internal literal-history bounds.
\includepdf[pages=-,pagecommand={\thispagestyle{empty}}]{efa2120.pdf}
\end{document}
'''
(HERE/'efa2120-complete.tex').write_text(wrapper,encoding='utf8',newline='\n')
print(json.dumps(provenance,indent=2))
