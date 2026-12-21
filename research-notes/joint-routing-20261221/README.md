# Two shorter proof searches

21 December 2026

[Paper proof](JointRouting.pdf) · [LaTeX source](JointRouting.tex) · [Replay](verify.py) · [Negative controls](test_mutations.py) · [Search and audit notes](audit.md)

| Theory | Previous | Working states | Program | Decoder |
| --- | ---: | ---: | --- | --- |
| Superexponential arithmetic | [181](https://github.com/elliotglazer/busy-beaver/blob/dd11d06009448125fd3fcaaf51a7d1befcbb5cb6/research-notes/records-20261220/SEFA181/Scaled.pdf) | [180](SEFA180.tm) | [13 rows](SEFA180.word) | [86 labels and one comparator](SEFA180.layout) |
| Zermelo set theory | [194](https://github.com/elliotglazer/busy-beaver/blob/dd11d06009448125fd3fcaaf51a7d1befcbb5cb6/research-notes/records-20261220/Z194/Z194.pdf) | [191](Z191.tm) | [15 rows](Z191.word) | [97 labels and one comparator](Z191.layout) |

For each row separately, with the displayed count $k$ and the indicated theory $T$, the paper proves

$$
\mathrm{EFA}+\mathrm{Con}(T)\ \vdash\
\forall n\ge k\ \forall b\
\neg\mathrm{Pr}_T(\ulcorner\mathrm{BB}(\dot n)\le\dot b\urcorner).
$$

This excludes every provable numerical value. Here SEFA adds totality of binary towers to elementary arithmetic and Zermelo set theory includes Foundation and full Separation. Consistency refers to ordinary first-order deductions with cuts. The exact equivalence of machine divergence with consistency in this argument is proved **inside the indicated theory**. The paper distinguishes those proofs from the elementary arithmetic used to rule out numerical upper bounds.

The new decoder uses [R. Gutin’s Fusion design](https://github.com/wlad-svennik/notes/tree/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/fusion) and the [common controller argument](../fusion-audits-20261221/FusionController.pdf). Each program file matches the corresponding earlier program for [SEFA](https://github.com/elliotglazer/busy-beaver/blob/dd11d06009448125fd3fcaaf51a7d1befcbb5cb6/research-notes/records-20261220/SEFA181/word.txt) or [Z](https://github.com/elliotglazer/busy-beaver/blob/dd11d06009448125fd3fcaaf51a7d1befcbb5cb6/research-notes/records-20261220/Z194/word.txt) byte for byte. The paper supplies the new tape, timing estimates and unbounded simulation in both directions. Each table starts in state 0 on a two-way blank tape. A line contains the source state, symbol read, symbol written, direction and destination state. A separate halt label is excluded from the count.

## Reproduction

Run from this directory with Python 3.10 or later and assertions enabled.

```sh
python -B -I -S verify.py
python -B -I -S test_mutations.py
```

The scripts use the standard library. The first reconstructs each program from its equations and each table from its signed layout. It also checks the tables directly, including blank startup and every transition between counter requests. The second checks 14 deliberate faults below the file-hash layer. These computations verify finite hypotheses. The proofs about arbitrary histories, interpretation of the rules and internal provability are mathematical arguments. There is no claim of state minimality or end-to-end proof-assistant verification.

[SHA256SUMS](SHA256SUMS) covers every other file in this directory. Compile the paper with three runs of pdfLaTeX.
