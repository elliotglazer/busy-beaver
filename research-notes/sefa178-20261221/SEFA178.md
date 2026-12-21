# The SEFA178 decoder and its elementary simulation

The 178-state machine passes the finite checks. The same thirteen guarded rows give the same numerical alarm as in [the original paper](https://github.com/elliotglazer/busy-beaver/blob/dd11d06009448125fd3fcaaf51a7d1befcbb5cb6/research-notes/records-20261220/SEFA181/Scaled.pdf). No additional consistency assumption is needed for the change of decoder.

## Reproduction

Run `python -B -I -S check_sefa178.py` with Python 3.10 or later. It reads four files, normalizes CRLF to LF and checks all four SHA-256 values.

| File | SHA-256 |
|---|---|
| machine.tm | `21e7111d092d6f505f6871a4ac620e866e0b423b8dd2e6a2558f4214d810ec39` |
| word.txt | `4aa0930fe8c118d927fd5c4303f92d21cd53217a50f4b6f1c4fcaaa535b9989d` |
| selected.layout | `cfea2d3f1dc487298bcf276abae988b715f782f4e9630d9cbee0319fabc95d30` |
| replay.json | `7ef67b50697d5812c913ae92dc73628c8e3a990760fe52b91dd985a74c2c10eb` |

The script reconstructs all 356 transitions using the [Fusion template](https://github.com/wlad-svennik/notes/blob/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/fusion/engine/template130.tm), checks each leaf and every metadata field, and recovers the SEFA179 layout and table hashes by undoing the edits. Five deliberately incorrect transitions fail the positivity-mask check even with the hashes ignored.

## One fewer decoder state

Number the two outgoing slots of vertex \(j\) by \(2j\) and \(2j+1\). A positive edge consumes the inspected bit, moving left. A negative edge backs up one bit, moving right. The branches used below preserve the inspected symbol. The decoder count decreases from 86 to 85 in addition to the 93 fixed states. Replace old vertices \(21=(20,40)\) and \(77=(20,18)\) by \(21=(20,-24)\), changing both slots 79 and 119 from \(-77\) to \(-12\). Redirect remaining references to 77 to 21, preserve signs, and decrease labels greater than 77 by one. The entry changes to 90. The header, reset and comparator remain 59, 16 and 68. In physical state numbers the map sends 164 to 87 and decreases each larger number by one, including the halt. Only four old source rows fail to commute directly with this map, at states 87, 164, 107 and 146 on input one.

Write \(yx1\) for the suffix in consumption order, with the head on the final one. The two old vertices already agree on zero. At an ordinary one the preceding bit \(x\) distinguishes the two destinations. The new paths are
\[
 21/1,\ 24/0,\ 23/1\ \longrightarrow 40,\qquad
 21/1,\ 24/1,\ 16/1\ \longrightarrow 18.
\]
Here \(j/b\) means reading \(b\) at vertex \(j\). Old 21 sees \(x=0\), and old 77 sees \(x=1\) outside the special paths below. The backward edge from 22 on one is safe with target 21. Either \(x=0\) so the backed-up zero follows the common edge, or \(x=y=1\) so the backed-up one selects 18.

At vertices \(j=39,59\) a one previously backed up to 77. When \(x=1,y=0\), backing up to 21 instead would wrongly select 40. These two vertices therefore use the existing route through 12. The full replacements, including the first move, are

| Context | Old path | New path | Exit |
|---|---|---|---|
| \(x=0\) | \(j/1,77/0,20/1\) | \(j/1,12/0,11/1,27/0,22/1,21/0,20/1\) | \(4\) |
| \(yx=01\) | \(j/1,77/1,18/1\) | \(j/1,12/1,30/0,7/1,C/1,16/1,18/1\) | \(3\) |

The \(C/1\) step is the reset edge at physical state 61. These cases exhaust the actual contexts in the two finite checks. Each path leaves the head one cell to the left, preserving every bit. No equivalence on arbitrary input suffixes is needed.

During boot the only exceptions are 497 length-seven paths from 59 with \(yx=01\), so \(433500+4\cdot497=435488\). The merged phase check uses 21 and 47 ordinary one branches of old 21 and 77. At 39 it uses the two special paths 25 and 15 times and at 59 it uses them 125 and 15 times. Thus the total window moves over the test phases rise by \(2(21+47)+4(25+15+125+15)=856\), from 577867 to 578723. The checker compares each phase length with its individual prediction. These are counts in a finite verification of branches.

## Numerical transfer

The unique halt edge is \(44,0\mapsto0,L,178\). Blank input reaches state 127 at move 435488 with head offset \(-10\), 581 marks, address 342, padding 444 and \((O,T,R,B,C,L,S)=(0,0,9,0,31,0,49)\). The entire tape, the selector scans and the thirteen local rewrites agree with the register simulation. The merged check gives 2998 sites, 2707 issued windows, 4398 phases, 4460 selector visits, 2998 success returns, 1399 failure returns and a single terminal route. The maximum is 333 moves per phase and two extra tests. The extra tests of \(L,C,O\) occur 58, 2 and 3 times. Separate propagation of positivity masks gives 202816 site/window/mask triples and 4106 cached phase inputs, allowing installation of \(W\) to empty \(S\).

The 238 letters reconstruct the thirteen §2 equations, with \(c>0\) and the additional guard \(a>0\) on row 13. The partial header `C*+` computes 993 over tail 49. There is no saved zero underneath. The ten blocks use \(a=9,\ldots,0\), \(b=0\), \(c=41-a\). Among the first 128 outputs the minimum is 28 and the maximum has 1385 bits at index 118. These lengths apply to individual expressions. The forced comparison at 41 discards the 46-bit output 130, \(35253431255044\), and caches the 75-bit output 129, \(23733932849941405763900\). For \(D(x,y)=(x+y)(x+y+1)/2+y\), the installation debit \(D(x,y)-1=D(x+1,y-1)\) for \(y>0\) shifts the surviving 128 entries and header up by one, leaving \(48=D(6,D(2,0))\). Cursor one observes zero. The next 130 observations see the shifted entries and six. Reset consumes two before observation and begins the ordinary search at cursor two with hidden bottom three.

Use the register proof in *Elementary bounds for three Fusion proof searches* with thirteen rows and the bounds of §8 of *Scaled*. Launch costs fewer than 4096 stages. At cursor \(x\) an epoch costs at most \(7(27x+1)+240(2x)=669x+7\) stages. For horizon \(N\ge2\) take \(J=2^{16}(N+1)^2\) and \(Z=2^{2^{10+80J}}\). The register bound gives at most \(Z^2\) instructions and file parameter at most \(2Z^2\). At most three requests per phase, each costing at most 32 times this parameter, give
\[
435488+(Z^2+1)(333+192Z^2)\le Z^6\le Z^{12}.
\]
The elementary proof-word construction and extraction remain those for the same thirteen rows. Hence \(E=\mathrm{EFA}\) proves \(\mathrm{Halt}(M_{178})\leftrightarrow\mathrm{Alarm}\). For \(U=E+\mathsf{Tower}\), §§3–7 of *Scaled* give \(E\vdash\mathrm{Con}(U)\to\mathrm{Div}(M_{178})\) and \(U\vdash\mathrm{Div}(M_{178})\leftrightarrow\mathrm{Con}(U)\). The reverse implication from divergence uses tower-bounded cut elimination inside \(U\).

In \(E+\mathrm{Con}(U)\), for every \(n\ge178\) and \(m\), pad the table, rename the halt and print a \(U\)-proof of survival through \(m\). A \(U\)-proof of the numerical universal upper bound at \(n,m\) would yield a \(U\)-proof of divergence and then of \(\mathrm{Con}(U)\). Formalized second incompleteness and verification on numerals of that constructed consistency proof give contradictory \(U\)-proofs. These outer proof operations are elementary. Ordinary consistency suffices here. Ruling out a proof in \(U\) of the false halting assertion separately uses arithmetic 1-consistency.

## Reuse

For a later Fusion layout with this exact word and checkpoint, run `python -B -I -S check_sefa178.py --candidate path/to/folder`. This mode passed on SEFA179 and SEFA180. It checks the full literal machine and the common numerical replay fields, leaving search provenance and optional `extra` data separate. Recompute the cut clock, phase maximum, extra tests, working-state count and time bound before reusing the proof. A different checkpoint also requires redoing the header, cache, debit and hidden-bottom analysis. The executable verifies the finite data. The unbounded implications above use the cited mathematical arguments.
