# R332 · ZF with a Reinhardt embedding

**332 working states.** The machine starts in state 0 on a blank two-way binary tape. It halts exactly when the theory ZFR specified below has an ordinary first-order refutation. EFA + Con(ZFR) proves, uniformly in the numeral b, that ZFR has no proof of BB(332) = b. These results have a paper proof with independent agent audits and executable checks.

ZFR is ZF without Choice, with a designated nonidentity elementary embedding of the universe into itself for pure membership formulas with all parameters. Separation and Collection allow the embedding in their formulas. The numerical bound uses first-halting time and ordinary consistency. [Paper (PDF)](paper.pdf) · [Paper (TeX)](paper.tex) · [Readable paper](paper.md) · [Transition table](machine.tm) · [Scope](PROJECT.md)

| Claim | Evidence |
|---|---|
| The exact numerical axioms hold in ordinary ZFR. The proof handles every gate input, including coincident labels and code 3. | [Forward translation and elementary bound](proofs/FORWARD-R332.md) |
| The native graph is total, single-valued and pure-elementary. | [Witness synchronization](proofs/MODAL-SYNCHRONIZATION.md) · [Independent audit](proofs/R332-SYNCHRONIZATION.md) · [Tuple projections](proofs/R332-RAW-PROJECTIONS.md) |
| The resulting embedding still moves a set after both set-theoretic interpretations and permits expanded Separation and Collection. | [Well-foundedness matrix](proofs/WF332-PROGRESS.md) · [Moved witnesses](proofs/MOVEMENT-TRANSLATION.md) · [Independent closure audit](proofs/R332-EXPANDED-CLOSURE.md) |
| The physical table carries out the enumerated numerical proof search. | [Physical certificate](physical-certificate.json) · [Executable replay](physical.py) · [Chang's register representation](../zf192/zf192.tex) |
| An arbitrary ZFR refutation supplies a numerical one. | [Ordinary proof translation and metatheory](proofs/ORDINARY-PRINTER-AUDIT.md) |
| EFA + Con(ZFR) rules out every ZFR proof of a specific numerical value. | [Paper](paper.md) · [Uniform numerical criterion](../../research-notes/sefa-bb-determination-20261127/NUMERICAL-DETERMINATION.md) |

For the ordinary cut-admitting proof coding specified in the paper, the elementary translations give a stronger statement. EFA itself proves that R332 halts if and only if ZFR has a refutation. The numerical BB result needs only elementary translation from a halt in one direction and a fixed ZFR proof in the other. [Ordinary proof printer](proofs/ORDINARY-PRINTER-AUDIT.md) · [Numerical proof search and physical time bounds](RAW-TO-TABLE.md) · [Independent release audit](AUDIT.md)

The table digest is `488604e8719bef9fc0d95be9c2618552f40817b1d19554108963f96430704373`. [Initializer and emitter receipt](receipt.json) · [Literal gate, word and transition constraints](source-and-covered.json) · [State identification](quotient.json) · [Checksums](SHA256SUMS)

### Reproduce

The [independent composition review](proofs/INDEPENDENT-COMPOSITION.md) checks the proof-size recursion and both directions. A [separate calculation](proofs/AGGREGATE-332.md) gives an explicit conservative fixed-height bound for the composite printer.

From this directory, use Python 3.11 or later in a checkout containing the sibling zf192 package.

```sh
python -B verify.py
```

The script stops at the first failure. It replays the physical table, checks the literal gate against an independent construction and runs the variable-scope, tuple, graph-witness, and mutation checks. Independent proof obligations extending the finite replays to all executions are in the paper.
