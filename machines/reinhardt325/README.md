# A 325-state machine for Reinhardt consistency

On a blank two-way binary tape, **R325 halts exactly when choiceless ZF with a Reinhardt embedding has an ordinary first-order refutation**. The paper proves this equivalence in EFA. For the same theory T, EFA + Con(T) proves that for every natural number b, T has no proof of BB(325) = b. [Paper (PDF)](paper.pdf) · [Readable manuscript](paper.md) · [TeX](paper.tex) · [Exact transition table](machine.tm)

The embedding is a designated nonidentity elementary map of the universe into itself, for all pure membership formulas with parameters. Separation and Collection permit formulas containing the function symbol j and arbitrary set parameters. The consistency predicate uses ordinary proofs allowing unrestricted cuts. The machine starts in state 0 and halts on entry into state 325. Its 650 rows have SHA-256 `a1f89754cc5442a7fbf7cf5a5b4a76a1f3c3ed0c5cee3d8ad12ec334994f6a17`. [Scope](PROJECT.md)

R325 moves the marker of the R332 construction to register 2. Its recompiled program contains 529 operations. Sharing decoder instructions and folding the resulting states with CaDiCaL gives the smaller table. The source audit handles the exceptional register where the old proof cannot be reused verbatim. The physical verifier checks the exact word, startup, the register routines and every decoder context. The full mathematical equivalence has a paper proof and independent agent reviews. [Source proof](SOURCE-AUDIT.md) · [Audit ledger](AUDIT.md) · [Implementation receipt](receipt.json)

From this directory in a checkout, run the following with Python 3.11 or later.

```sh
python -IB verify.py
```

The check reads the release artifacts and the tracked sibling packages for R332 and Chang's ZF192. A SAT solver is unnecessary for checking the table. [Physical verifier](physical.py) · [Source checker](check_source.py) · [Checksums](SHA256SUMS)
