from pathlib import Path
s=Path('efa3179.tex').read_text(encoding='utf-8')
s=s.replace('A 3,179-state ordinary-EFA consistency machine','A 2,779-state ordinary-EFA consistency machine')
s=s.replace('The resulting blank-tape binary machine has 3,179 working\nstates.','A finite projection on every read row permitted by the invariant\nthen gives a blank-tape binary machine with 2,779 working states.')
s=s.replace('The new table is \\path{efa3179.tm}', 'The new table is \\path{efa2779.tm}')
s=s.replace('880394f88ab078d6963cab6fd868df5c432b8f9977ef3787d259802840a1a3ee','5a847cdc3a36117855fbcdc6a4c0ae6aa8c88b387cc230d8b52438b1bfdfe0a1')
s=s.replace('Its working states are $0,\\ldots,3178$, start state $0$, terminal $3179$,\nand it has 6,358 total transition rows.','Its working states are $0,\\ldots,2778$, start state $0$, terminal $2779$,\nand it has 5,558 total transition rows. All 2,779 states are graph reachable.')
s=s.replace('The count is 1,355 shared body controls\nplus 1,824 blank-initialization controls. The latter load precisely the\nsame logical file as EFA9840.','Before the final row projection, the fully quotiented shared engine\nhas 1,355 body controls plus 1,824 initialization controls, for a\n3,179-state intermediate. The final projection is instead applied\ndirectly to the raw 1,452-control header engine plus the initializer.\nBoth initialize precisely the same logical file as EFA9840.')
where=s.index('\\section{EFA bounds and literal histories}')
addition=r'''\section{Projection on every read row permitted by the invariant}

Prepend the same 1,824-state initializer to the 1,452-state raw header
engine, before full-table quotienting. This gives 3,276 raw controls.
Define a finite set $S$ of state/read-bit pairs by the following covering
families, replaying literal steps and retaining their actual row indices.
\begin{enumerate}
\item The entire exact blank initialization and the two boot steps.
\item All 48,128 emission windows: every opcode and every previous
      eight-bit scratch mask.
\item All 352 possible valid returns: three outcomes for each pop,
      and outcome zero for each push, using the recorded address.
\item All appropriate local core windows. Omit trap and done; the
      invariant excludes the former and the return windows cover the
      latter. At home only delimiter $D$ is possible. At seek exclude
      exterior $E$, because a valid stack operand cannot pass the
      final delimiter. At every other phase include all four symbols.
      For each case include all four assignments of the two neighboring
      bits and replay the whole binary macro, rejecting a read beyond
      that finite neighborhood. This gives 912 local cases.
\end{enumerate}
The union has 5,565 distinct raw read rows. The header, file and return
invariants prove that every step of every valid execution belongs to
this union, for arbitrary finite stores. This conclusion does not
come from the 940 sampled full-file fixtures. The complete glue checker
establishes the emission/return read bounds; the core checker and
relocation equations establish the complete local paths.

The supplied \path{partial-certificate.json} gives a map $f$ from
covered raw states to $0,\ldots,2778$. Its exact SHA256 is
\begin{center}\small\texttt{b8a19de3a3c54727dae1f1542263f64401b7c351d5e286e1ab41b74991346157}.\end{center}
An unused marker $-1$ is allowed only where no covered row or covered
incoming target requires that state. Extend $f$ on the raw halt to
$f(3276)=2779$. The independent literal checker verifies $f(0)=0$,
that every retained class occurs, and the exact equations
\[
 \delta_{\rm new}(f(q),b)=(w,d,f(u))
 \qquad\text{whenever }(q,b)\in S
 \text{ and }\delta_{\rm raw}(q,b)=(w,d,u).
\]
All 5,565 equations pass; exactly one covered row enters halt.
A strict parser checks all 5,558 printed rows, binary symbols, unit
movements, totality and target ranges. Changing a covered output bit
causes the independent projection checker to reject the result.
Unconstrained rows are filled with preserving right-moving self-loops.

The finite greedy folding procedure tries forward and reverse state
orders. These give respectively 2,779 controls after four rounds and
2,781 after three rounds; the smaller actual result is selected.
Correctness depends on the checked row equations and invariant,
not on optimality or correctness of the greedy search procedure.
A subsequent full-table bisimulation and reachability check leaves
all 2,779 controls. The synthetic accepting blank machine has 506
controls under the same construction and still halts at step 29,545.

For the forward simulation, induct on the expanded valid raw execution.
Its next read row lies in $S$, so the projected machine has the same
tape, physical head and next mapped control. In the reverse direction,
a checked projected halting history of duration $t$ must agree with
the unique valid raw path up to $t$ by these equations and determinism.
If the raw machine had not accepted, its control at time $t$ would be
a working control mapped to a working control, contradicting the
projected terminal row. One obtains the raw path by expanding at most
$t+1$ positive-duration VM instructions, or stopping at raw acceptance.
The fixed map and finite mask add no growth to the elementary bounds
below; bounded induction proves this exact trajectory comparison in EFA.

'''
s=s[:where]+addition+s[where:]
s=s.replace('node reduced/build-header.mjs --decode\n','node reduced/build-header.mjs --decode\nnode reduced/build-partial.mjs\nnode reduced/check-partial.mjs\nnode reduced/check-final-quotient.mjs\n')
s=s.replace('It emits \\path{reduced/efa3179.tm} and a receipt containing every count\nabove.','The first builder emits the 3,179-state full-header intermediate.\nThe second emits \\path{reduced/efa2779.tm} and its finite projection\ncertificate; the third independently parses and checks that literal\ntable against every covered row. The final command checks graph\nreachability and maximal full-table state bisimulation.')
Path('efa2779.tex').write_text(s,encoding='utf-8')