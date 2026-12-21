# SEFA in 179 working states

The [binary transition table](machine.tm) shares one comparison branch with an existing decoder state. The preceding [180-state construction](https://github.com/elliotglazer/busy-beaver/tree/f2312bb4cddcb9105d2bb888a2662761ca3ef452/research-notes/joint-routing-20261221) used a separate comparator. Both tables search with the same [thirteen numerical rules](word.txt).

For $U=\mathrm{SEFA}$, elementary arithmetic with totality of binary towers, the [paper](SEFA179.pdf) proves

$$
\mathrm{EFA}+\mathrm{Con}(U)\ \vdash
\forall n\ge179\ \forall b\,
\neg\mathrm{Pr}_U(\ulcorner \mathrm{BB}(\dot n)\le\dot b\urcorner).
$$

Here consistency means ordinary consistency with unrestricted cuts. The proof uses the internal divergence equivalence in $U$ and the direction from consistency to divergence in EFA. This excludes every provable numerical value. Excluding proofs of a false halting assertion is a separate question.

## Implementation and evidence

* [Paper source](SEFA179.tex) and [independent audit](SEFA179.md).
* [Signed decoder layout](selected.layout), [finite counts](replay.json) and [portable checker](check_sefa179.py).
* [Original calculus and proof transformations](https://github.com/elliotglazer/busy-beaver/blob/dd11d06009448125fd3fcaaf51a7d1befcbb5cb6/research-notes/records-20261220/SEFA181/Scaled.pdf), [controller proof](https://github.com/elliotglazer/busy-beaver/blob/dd11d06009448125fd3fcaaf51a7d1befcbb5cb6/research-notes/fusion-audits-20261221/FusionController.pdf) and [R. Gutin’s Fusion template](https://github.com/wlad-svennik/notes/tree/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/fusion).

Run the following command from this directory with Python 3.10 or later and assertions enabled. It requires only the standard library.

```sh
python -B -I -S check_sefa179.py
```

The checker rebuilds 358 transitions, reverses the changes to recover the earlier table and layout digests, replays the first 433,500 steps and checks 4,398 merged phases. It also checks 202,816 individual register-mask cases and rejects five transition mutations. The finite checks support the paper proof. The general arithmetic deductions have not been formalized in Lean.

State 179 is the separate halt. The SHA-256 digest of the table with LF line endings is `c8669c0ba927eaa5c3bdff6e9db90924578e5a8737103e6ccdb5926d2e4ff062`. The [manifest](SHA256SUMS) covers all other files in this release. The TeX source takes three passes of pdfLaTeX.
