from pathlib import Path
ROOT=Path(r'C:/Users/glaze/.codex/visualizations/2026/10/17/01a14846-7b43-7992-86f1-860f7b735194')
HERE=ROOT/'efa-optimizer2-20261127'
s=(ROOT/'efa-optimizer-20261127/efa2120/efa2120.tex').read_text()
changes={
'2,120':'2,049','2120':'2049','2119':'2048','4,240':'4,098',
'40411067e94a80ab8884fb3d3ea31005d4af41bfa2fc4820d422beeb651547ab':'2640d92a46814015fd6109f457e8279011cea9ace3c7819ccda1cde7964f9692',
'136':'144','7,529':'6,835','7529':'6835','7,541':'6,847','7541':'6847',
'1,078':'979','ten padding zeros':'twelve padding zeros',
'1,212,785':'1,004,489','1212785':'1004489','-15091':'-13705',
'1,092':'993','1,395':'1,300','1,139':'1,169','2,534':'2,469',
'34,816':'36,864','252':'260','408':'432',
'4,308':'4,168','5,068':'4,938','2,476':'2,282','928':'967','511':'526',
'd3d41ddc7690e872aa37a16a3ca3ae046637074b262dac60ee05be1dd57adfe2':'f6e0bad1a4e6b8d5dc3308a525e887496a52dd0fdfbaa933e7de668f2f507092'
}
# Avoid modifying 1408 by the isolated 408 substitution.
changes.pop('408')
for a,b in changes.items():s=s.replace(a,b)
s=s.replace('tests 408 choices','tests 432 choices')
s=s.replace('For a record with $k$ metavariables, $0\\leq k\\leq5$, emit $k$ parse',
'For a record with $k$ metavariables, $0\\leq k\\leq5$, emit $k$ parse')
a=s.index('Four additional symbols abbreviate')
b=s.index('\\section{Parsing and restoration',a)
s=s[:a]+r"""Eight additional symbols abbreviate fixed consecutive literal
operations. A single splice opcode $\mathsf C$ is followed by the raw
operand $0^d1$, where $d=k-1-j$ for the current variable.
The exact prefix code is:
\begin{center}
\begin{tabular}{ll|ll|ll}
operation&code&operation&code&operation&code\\\hline
0&1010&1&011&01&1110\\
001&100100&0011&100101&00111&0101\\
1001&1011&00101&11011&001101&1111\\
001100111&0100&$\mathsf P$&1100&$\mathsf Q$&11010\\
$\mathsf G$&1000&$\mathsf E$&10011&$\mathsf C$&00
\end{tabular}
\end{center}
These are the leaves of a binary prefix tree. Run reads cursor
bits to a leaf and calls its indicated routine. At $\mathsf C$ it
temporarily stops decoding codewords and reads raw zeros, pushing one
depth marker per zero, until the terminating raw one. It then invokes
the shared splice routine. All operands in the fixed image satisfy
$0\leq d<k\leq5$. An exhausted cursor rejects.
The skip decoder reads the same codeword tree. At $\mathsf C$ it too
consumes raw zeros until the raw one, without changing depth or pool,
and then resumes codeword skipping. At $\mathsf E$ it returns to
selector processing. Thus skip cannot mistake operand bits for a
record boundary or another instruction.

A one selector bit skips a complete record. Zero runs the selected
record, preserving earlier pool fields as an unused suffix. Every
new record parses its own $k$ fields before using any splice.
A literal phrase executes its listed pushes in their listed order.
Since individual pushes prepend, this is exactly the original
reversed-template sequence. There is no raw-tree ROM opcode.
Huffman optimality and the heuristic used to choose phrases are
irrelevant: expanding the codewords and their raw operands gives
the exact 61 original primitive operation lists.

""" +s[b:]
old="""At the first parse of a selected record the pool is empty.
For each $\\mathsf P$, read one tree $x_j$, pushing its bits onto
temporary, then move temporary to pool. After $k$ such parses the pool is
\\[
             x_{k-1}x_{k-2}\\cdots x_0 .
\\]"""
new=r"""At the beginning of a trial the pool is empty. At the first parse
of a later record it may contain an earlier-record suffix $W$.
For each $\mathsf P$, read one tree $x_j$, pushing its bits onto
temporary, then move temporary to pool. After $k$ such parses the pool is
\[
             x_{k-1}x_{k-2}\cdots x_0 W .
\]"""
assert old in s
s=s.replace(old,new)
s=s.replace("""Since $d<k$, the required field
always exists after successful parsing.""","""Since $d<k$, the required field
always lies among this record's new fields. No splice reads into the
old suffix $W$, which is preserved even if treated as arbitrary data.
The actual $W$ consists of prior successfully parsed fields.""")
s=s.replace("""On rejection clear every stack except the persistent
counter and unchanged ROM, including a partially parsed pool and
partially restored stash.""","""On rejection clear every stack except the persistent
counter, unchanged ROM and old cursor, including a partially parsed
pool and partially restored stash. The cursor is a suffix of the fixed
ROM and is not used during counter increment or setup. The next
nonempty-goal dispatch clears it before copying the ROM and reading a
new selector. This postpones a redundant clear without exposing any
stale cursor bit to instruction decoding.""")
s=s.replace('plus the fixed goal. A current pool contains at most $L$ bits.',
'plus the fixed goal. The retained pool contains fields from the whole current trial, whose total is at most $L$ bits.')
s=s.replace('The build is fixed to four literal phrases and width 14;',
'The build is fixed to eight literal phrases, unary splice operands, retained trial fields, deferred cursor clearing and width 14;')
s=s.replace('A zero-parameter clause is also tested.',
'Thirty reset-to-selector tests verify that old cursor data is discarded before decoding. A zero-parameter clause is also tested.')
s=s.replace('with arbitrary pending and input suffixes','with arbitrary pending, input and old-pool suffixes')
s=s.replace('source, literal\n table','source, literal\n table')
(HERE/'efa2049.tex').write_text(s,encoding='utf8',newline='\n')
print('efa2049.tex written')
