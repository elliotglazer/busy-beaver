# Fusion controller audit

Theorem 1 of `FusionController.tex` proves in elementary function arithmetic that blank-tape halting of each specified table is equivalent to a finite numerical derivation of 2 and to the POPWIP sequent with no premises and conclusion 0 ∼ 1. The argument is a mathematical proof with finite checks. Interpreting the eight rows as a consistency test for a named theory is a separate step.

## Inputs and replay

The source is R. Gutin’s [Fusion tree](https://github.com/wlad-svennik/notes/tree/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/fusion) at revision `149f332fb84dfb1ba59ae2cac7aed308d2e6c690`. The files are `machine.tm` and `word.txt` under each of `machines/PA140`, `machines/Z2_141` and `machines/ZF145`. The appendix contains all 852 transitions and 24 row expressions. The checker uses the Python standard library and carries the six SHA-256 digests for LF line endings. It converts CRLF to LF in memory. No checkout files are modified.

Run in the directory of the manuscript with Python 3.10 or later.

```sh
python -B -I -S check_controller.py
python -B -I -S test_controller.py
```

To compare the appendix against an existing checkout as well, run `python -B -I -S check_controller.py path/to/notes/fusion`. Both input modes passed. The standalone checker reads the appendix and verifies the machine and word digests. It checks the local tape identities, full blank-tape prefix, postfix parse, sequent shape, bootstrap values and closure of the instruction windows. Its register graph is assembled independently from the words and the listing in §3. The finite checks use no upstream program imports.

| Working states | Cut time | Sites | Distinct issued windows | Phases | Maximum window moves |
|---:|---:|---:|---:|---:|---:|
| 140 | 432506 | 1928 | 1744 | 2833 | 351 |
| 141 | 438470 | 1984 | 1794 | 2915 | 351 |
| 145 | 436482 | 2285 | 2065 | 3356 | 351 |

The supplementary tests rejected five in-memory changes per instance. These changed a one scan, forced an initial halt, changed a controller write, removed the last row’s C, or supplied a nonatomic premise. The tests also exercised 1,380 small register inputs per instance across fetch, push, comparison, reset and alarm. The unbounded conclusions use the inductions in the manuscript.

## Interface

A proof code begins with a one, followed by eight unary-delimited fields per line. They are kind, output, row, a, b, c, implication index and antecedent index. The references are earlier one-based line numbers. The implication has code E(x,y) and the antecedent has code x. The numerical derivation extracted from a halt at time t uses at most t+1 lines and fields at most t+2. Equations (1) and (2) bound the reverse construction.

Compile the standalone `amsart` source with pdfLaTeX until the references settle. The supplied PDF was checked for unresolved references and overfull boxes.
