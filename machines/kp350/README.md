# KP350

This binary Turing machine has 350 working states. Started in state 0 on an all-zero tape, it halts if and only if classical Kripke–Platek set theory with Infinity has an ordinary first-order proof of contradiction. The consistency predicate allows unrestricted cuts. The theory includes full set induction, bounded Separation and bounded Collection.

**Numerical bound.** EFA + Con(KP) proves that, for every natural number \(b\), there is no KP proof of the sentence \(BB(350)=\bar b\), using the maximum-running-time convention. The paper proves two implications in different theories. EFA converts a supplied halting history into a KP refutation. KP proves internally that an ordinary KP refutation gives a halting computation. Together these suffice for the numerical bound. [Paper](paper.pdf) · [TeX source](paper.tex) · [Independent source review](calibration/independent-review.md)

**Construction.** The machine searches a numerical proof calculus derived from James Chang's ZF192 interpreter. A closed syntactic predicate certifies bounded matrices where Collection requires them. Set induction accepts arbitrary matrices. Reusing common sequences of interpreter instructions allows the two changed decoder blocks to share physical states. [Literal transition table](kp350.tm)

**Evidence.** The table has 700 transition arms. The compiler replay checks 16,258 instruction windows at 7,152 program sites, all 731 covered transitions of the 433-state intermediate table, and the entire 44,269-step startup. The source proof explains why these checks apply throughout the blank-tape run. The KP calibration and the numerical bound have paper proofs. The upstream Lean files supply generic logical lemmas.

The SHA-256 of the LF-terminated transition table is `c556dd77c88f99e1a28b834ca1973fbf7ab15da861036cdc965c6b36ba13dd04`. Each row gives the state, read bit, write bit, head direction and successor. State 350 is the halt label.

## Reproduction

From this directory run the three checks below with Python 3. The first reconstructs the table from the archived source words and compares the result with the published bytes. The other two reconstruct the axiom expressions and test the numerical formula decoder.

```sh
python -I -B physical/verify.py
python -B calibration/check_source.py
python -B calibration/raw_codes.py
```

The construction and review notes cover the [decoder and quotient](physical/README-PHYSICAL.md), [proof calculus](calibration/CALCULUS.md), [derivation of the ordinary set axioms](calibration/SET-BASIS.md), and [enumerator and EFA argument](calibration/THEOREM.md).
