"""Assemble a complete PRA241 proof from the frozen PRA243 candidate and the new literal binding."""
from pathlib import Path
import hashlib
here=Path(__file__).resolve().parent
old=(here.parent/'pra243'/'protocol-a-candidate'/'pra243.tex').read_bytes()
assert hashlib.sha256(old).hexdigest()=='df8bdb201f090816920e10f9d0bb788d955cb17cd25d778bd057039b03efe843'
t=old.decode()
t=t.replace('A 243-state ordinary PRA consistency machine','A 241-state ordinary PRA consistency machine')
t=t.replace('An existing integer-register proof search compiles to 243 binary working','Six changes to the physical decoder of an integer-register proof search give 241 binary working')
t=t.replace(r'\path{native/machine.tm}',r'\path{machine.tm}').replace('1a6dfa35fc90332e7044f9f524ec2711928eb9f65aae6d4f06b2bf3d5f2d532d','7da395ee134e50b7c323fdb335e220ffbd5193a61f1469546e95094b849eaf33')
t=t.replace('zero through 242 are working states, and 243 is its halt.','zero through 240 are working states, and 241 is its halt.')
t=t.replace('All 486 working rows','All 482 working rows').replace(r'\(\leq\)533',r'\(\leq\)542')
t=t.replace(r'Relabeling all working controls by the checked 244-label conjugacy preserves each individual step and halt,\allowbreak{} not merely the endpoint.',r'The rooted simulation map below preserves every literal write, unit move, control image, and halt status between the expanded decoder and its dense quotient.')
t=t.replace('between the 243-state table','between the 241-state table')
i=t.index(r'\section{Finite bindings and reproduction}')
t=t[:i]+r'''
\section{The six table changes}
The inherited expanded sparse table has 243 working controls, root 84,
start 74, and halt 254. Relative to the table with hash
\nolinkurl{eafd9711fb2b8d4e281e10e3d738f56d303d970200c61e6618028baf759cb14d},
exactly these six instructions are replaced:
\begin{center}
\begin{tabular}{rrrrr}
\toprule
State & Read & Write & Move & Successor\\
\midrule
519 &0&0&L&603\\
1307&0&0&L&603\\
577&0&0&L&554\\
577&1&1&L&572\\
578&0&0&L&554\\
578&1&1&L&572\\
\bottomrule
\end{tabular}
\end{center}
The new expanded table is \path{edited-native.tm}, with hash
\nolinkurl{f6322f0aa4ca6f86cbcec7f18c6fbb661fd90b7c72d3ace894361f558b2f89e0}.
The pairs \(519,1307\) and \(577,578\) each have identical actions on both
read bits in this table. The decoder proof uses the expanded table after
these replacements. For each of the 5,117 cases it starts from the original
full symbolic frame, allows every nonnegative affine padding and finite
file in the stated domain, and checks the advertised next frame (or halt)
by executing the altered literal control. The selection, carry, rollback,
append-one and return lemmas use exactly the same 45 protected rows.
This replay checks each individual register instruction. Every pure jump
has its own case. No source reachability restriction is needed. Bare
one-step equivalence with the original expanded table would not justify
the six changes; the newly verified whole-frame endpoints justify them.

To verify the quotient, start the map \(\pi\) with \(74\mapsto0\) and
\(254\mapsto241\). For every reached expanded native control \(q\) and
each read bit, require the dense row at \(\pi(q)\) to write the same bit
and move in the same direction. Assign its next state as the image of
the expanded successor, or check the assignment if already present.
This reaches all 243 expanded working controls and all 241 dense working
controls, and only expanded control 254 maps to dense halt. Thus on an
arbitrary common tape and head, both records make exactly the compared
step, and their new state labels are again related. Induction on the
bounded history length, using the product of the local row checks,
transfers both checks of a supplied flat history and the resulting
halting controls inside PRA. A reverse history starting from the blank
state uses the deterministic expanded start and the actual input bits,
so it needs no choice of inverse to the many-to-one map.

\section{Finite bindings and reproduction}
In the \path{research/pra241} directory execute:
\begin{lstlisting}
python -B ../pra243/check_seeds.py
node ../pra243/register_check.cjs
python -B check.py
python -B negative.py
\end{lstlisting}
The first two checkers bind the common ordinary/equational source
applications. They check the 822 seed rows, reject a wrong mask endpoint,
match every primitive register row to its block, and compute all eleven
emitted heads over arbitrary parameters. Their semantic negatives include
a modified guard destination and a changed symbolic copy.
The updated physical checker verifies every expanded and quotient row,
every physical case from its full symbolic precondition, and every one
of the 128,704 dense and expanded startup steps, including the final
full spare suffix. Six controls perturb semantic frame or file effects.
A seventh test redirects both corresponding accepting rows (expanded
68/read1 and dense 27/read1) to their own working controls. After
allowing exactly that input change, the actual CH computation fails its
marked-file branch requirement while the quotient identities still hold.
The case count is 2,326 decrement branches, 1,626 increments, 1,084
continues, 80 breaks and one halt, at most 542 symbolic steps per case.
The outside-span constant in the flat time proof is \(D=86\). The
factor 600 still dominates every expanded symbolic length. The physical
case transcript has SHA-256
\nolinkurl{7f0e080972b3966b7467e973935e4f61dd5db939b5f35433b3e3ce3b5d12acca}.
The literal source sites have SHA-256
\nolinkurl{6d2d4d39ebfee6996ddc8a37c01748b3f27720a5f5c8ca229d146d888112ed6c}.
The project ledgers and receipts identify the source files, computations
and independent review scope. The resulting ordinary-PRA theorem is
submitted for independent review of this table and its transfer.
\end{document}
'''
(here/'pra241.tex').write_bytes(t.encode())
