from pathlib import Path
p=Path(__file__).parent;root=p.parent
s=(root/'efa1988-20261127/efa1988.tex').read_text()
replacements={
'1,988':'1,922','efa1988.tm':'efa1922.tm','0,\\ldots,1987':'0,\\ldots,1921','terminal control is 1988':'terminal control is 1922','3,976 rows':'3,844 rows',
'8f899eca81c37f4aa19b1ce0005173cc4b54f8686ed4bb47ce747c204d2526df':'e9de5aaa6217c1b21e9153453be2c3ec2ca777e1cb9c03b1700b140bd45fc6bf',
'less than 1988':'less than 1922','1988. Tape':'1922. Tape','raw halt to 1988':'raw halt to 1922',
'The VM has 144':'The VM has 121','The emitted ROM has 6,835 bits and 61 records.':'The emitted ROM has 7,252 bits: a 40-bit initialization record followed by the 61 clause records.',
'For a record with $k$':'For a clause record with $k$',
'Eight additional symbols':'Six additional symbols','There is no raw-tree ROM opcode.':'There is no raw-tree ROM opcode.',
'The 144 addresses require eight scratch bits at $-3,\\ldots,-10$.':'The 121 addresses require seven scratch bits at $-3,\\ldots,-9$.',
'exactly 18 transitions':'exactly 16 transitions','also in 18 moves':'also in 16 moves',
'1,169 states':'1,065 states','2,447':'2,344',
'$144\\cdot2^8=36,864$':'$121\\cdot2^7=15,488$','all 260 possible':'all 237 possible','4,054 covered':'3,925 covered','4,894 raw':'4,688 raw',
'2,168 startup/boot, 967 entry, 526 return, and 393 core':'2,212 startup/boot, 842 entry, 478 return, and 393 core',
'tests 432 choices':'tests 363 choices','the 260 feasible':'the 237 feasible',
'Put $R=6835$, $N=144$, $K=366$.':'Put $R=7252$, $N=121$, $K=366$.',
'at most $L+2$ record decisions':'at most $L+4$ decisions, including initialization',
'(R+1)(L+3)(M(L)+3)':'(R+1)(L+4)(M(L)+3)',
't(L)=94303117+2^{L+1}U(L)':'t(L)=106149051+2+2^{L+1}U(L)',
'The initial file contains 6,847 cells':'The initial file contains 7,264 cells',
'Expand cold startup and at most $t+1$':'Expand cold startup, the two boot moves, and at most $t+1$',
'$6847+t+1$':'$7264+t+1$',
'D(t)=94303117+100(t+2)(6847+t+40)':'D(t)=106149051+2+100(t+2)(7264+t+40)',
'8b0696f14309d10364844d554f91072276ffbabc6ebc7ebeb69644b5f37e084f':'cfc354e16288db173b42e58678bea136bfde24bc951da7c23d2bf6849a70b343',
'node experiment.mjs':'node build.mjs','node verify-semantics.mjs':'node semantic.mjs',
'fixed to eight literal phrases':'fixed to six literal phrases',
'Thirty reset-to-selector tests verify that old cursor data is discarded before decoding.':'Thirty reset-to-selector tests verify complete reinitialization. Twenty additional cases execute and skip the initialization record with arbitrary retained input, counter and pool suffixes.'}
for a,b in replacements.items():
 assert a in s,a
 s=s.replace(a,b)
a=s.index('The exact prefix code is:');b=s.index('These are the leaves',a)
s=s[:a]+r'''The exact prefix code is:
\begin{center}
\begin{tabular}{ll|ll|ll}
operation&code&operation&code&operation&code\\\hline
0&1001&1&010&01&011\\
001&0000&0011&1011&00111&001\\
1001&1010&001101&1101&$\mathsf P$&1100\\
$\mathsf Q$&10000&$\mathsf G$&0001&$\mathsf E$&10001\\
$\mathsf C$&111&&&&
\end{tabular}
\end{center}
'''+s[b:]
s=s.replace('For a clause record with $k$',r'''\paragraph{The fixed initialization record.}
Its primitive instructions are exactly the 23 bits of the original goal
in reverse order, followed by $\mathsf G,\mathsf E$. It contains no
parse, splice or comparison instruction. Independent decoding checks
this literal sequence. Its purpose is to reuse the ordinary interpreter
to construct the initial goal rather than hard-code 23 pushes in control.
The user selector never addresses this record.

For a clause record with $k$''',1)
s=s.replace('The skip decoder reads the same codeword tree.', 'The skip decoder reads the same codeword tree.')
s=s.replace('A one selector bit skips a complete record.',r'''At every nonempty-goal dispatch, before reading a user selector,
the skip decoder unconditionally skips the initialization record.
A one selector bit then skips a complete clause record.''')
s=s.replace('the exact 61 original primitive operation lists.', 'the exact 61 original primitive operation lists, plus the separately checked fixed initialization sequence.')
a=s.index('At $\\mathsf E$, dispatch peeks pending:');b=s.index('Induction over certificate nodes',a)
s=s[:a]+r'''At $\mathsf E$, dispatch peeks pending:
empty accepts; otherwise it restores the peeked bit, clears the old
cursor and copies unchanged full ROM to cursor. It skips the fixed
initialization record once, then reads a user selector. Skipping that
record consumes only its ROM bits; its literal pushes and $\mathsf G$
are not executed. Hence clause indices and candidate scripts remain
exactly as before.

At trial setup, input, goal, expected and all field scratch are empty. Copy
the persistent counter to input, clear cursor, copy full ROM, and
enter the execution decoder directly. Executing the initialization
record builds precisely the original goal on expected, and $\mathsf G$
transfers it to the empty pending stack. $\mathsf E$ enters dispatch
with nonempty pending, so this setup cannot accept. It leaves input,
counter, ROM, pool and field scratch unchanged; temporary and expected
are empty. The following skip reaches exactly the first true clause.
These claims hold for arbitrary finite candidate words. Each trial
therefore begins at the same logical proof-search boundary as in Part I.

All normal returns establish the empty scratch-stack preconditions
just used. On rejection clear every stack except the persistent
counter, unchanged ROM and old cursor, including a partially parsed
pool and partially restored stash. Counter increment does not read
cursor. It carries over leading ones, replaces the first zero by one,
and restores carried bits as zeros; carry past the end appends a new
zero digit. Setup clears the old cursor before its initialization copy
and execution. Thus a rejected partial operation cannot leak state into
a later trial. The reset and setup loops terminate on finite words.

'''+s[b:]
a=s.index('\\paragraph{Cold startup.}');b=s.index('\\paragraph{Addresses and stack operations.}',a)
s=s[:a]+r'''\paragraph{Cold startup.}
The initializer prints the 7,252 ROM bits densely, then expands each
bit $b$ into the represented pair $1b$. The greatest zero run in this
fixed payload is five. It prints six zeros, a leading sentinel one,
the payload, a trailing sentinel one, and eight zeros. This is a fixed
7,268-bit word. The existing block printer uses width eight, 909 blocks,
and four padding zeros, taking 852,665 steps.

After finding the right six-zero marker the converter erases the
trailing sentinel and works right to left. At a frontier $j$, the
unprocessed prefix ends at $j$, the next two cells are zero, and the
already expanded suffix starts at $j+3$. It erases the next source
bit $b$, writes a high one at $j+2$, and shifts the expanded suffix
right by one cell while carrying $b$. Each old high bit is one;
the first zero high bit ends the carry. The reverse scan walks the
new high bits back to the erased zero, establishing the same
frontier invariant one position left. A zero source bit probes
left to a one or the six-zero marker, then restores the frontier.
The leading sentinel prevents source zeros from blending with the
marker. Processing that sentinel creates a leading $11$ pair;
detecting the left marker changes it to the last leading $01$
delimiter. Fixed walks install the other delimiters and the two
zero guard bits. The final scan appends the trailing delimiters and
returns to the guard.

For this theorem the initializer obligation is only its single,
fixed blank run. Two implementations replay that entire run, using
a byte array and a set of signed coordinates. After
$B=106,149,051$ transitions the head is at $-7277$, at the first
delimiter of precisely the required 7,264-symbol logical file.
Both guard bits and the right exterior are zero, and 911 harmless
ones remain left of the guard. No earlier transition halts or
enters the file engine. The second replay checks the projected
literal table on every one of those transitions. Thus bounded
finite induction verifies this constant postcondition in EFA;
no uniform decompression claim is needed. Two further boot moves
enter the canonical first instruction. The raw initializer has
1,179 printer states and 100 converter states.

'''+s[b:]
s=s.replace('All parsed parameter bits,','The additional initialization executes once per trial and its fixed\nrecord is skipped before each selector. All parsed parameter bits,')
s=s.replace('The semantic changes from EFA2120 to this unchanged 144-instruction\nVM received an independent paper review at the EFA2049 stage. The\nnew initializer is separately bound by the complete fixed-run replay.\nThe conclusion is a paper proof with finite replay evidence.', 'The prior parameter-pool implementation was independently reviewed.\nThe new fixed-goal record and exact physical binding are described\nabove and included in the new review packet. The conclusion is a\npaper proof with finite replay evidence.')
# Semantic bound explicitly identifies extra setup work.
s=s.replace('including setup, intermediate splices, rejection and carry:', 'including setup, the fixed initialization record, intermediate splices,\nrejection and carry:')
s=s.replace('An empty pending-judgment list', 'During certificate checking, an empty pending-judgment list').replace('Induction over certificate nodes', 'After initialization, induction over certificate nodes').replace('after each successful record.', 'after each successful clause record.')
assert '1988' not in s
(p/'efa1922.tex').write_text(s,encoding='utf8',newline='\n')