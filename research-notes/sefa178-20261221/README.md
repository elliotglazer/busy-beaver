# SEFA in 178 working states

The [binary table](machine.tm) uses an adjacent bit to distinguish the two branches now handled by one state. Two callers need a different route because the same bit would give the wrong answer. The [179-state predecessor](https://github.com/elliotglazer/busy-beaver/tree/8f00289bda64defa0111835a1a401a78283c3367/research-notes/sefa179-20261221) and this machine use the same [thirteen numerical rules](word.txt).

For $U=\mathrm{SEFA}$, elementary arithmetic with totality of binary towers, the [paper](SEFA178.pdf) proves

$$
\mathrm{EFA}+\mathrm{Con}(U)\ \vdash
\forall n\ge178\ \forall b\,
\neg\mathrm{Pr}_U(\ulcorner \mathrm{BB}(\dot n)\le\dot b\urcorner).
$$

Here consistency means ordinary consistency with unrestricted cuts. The proof uses the internal divergence equivalence in $U$ and the direction from consistency to divergence in EFA. This excludes every provable numerical value. Excluding proofs of a false halting assertion is a separate question.

## Implementation and evidence

* [Paper source](SEFA178.tex) and [independent audit](SEFA178.md).
* [Signed decoder layout](selected.layout), [finite counts](replay.json) and [portable checker](check_sefa178.py).
* [Original calculus and proof transformations](https://github.com/elliotglazer/busy-beaver/blob/dd11d06009448125fd3fcaaf51a7d1befcbb5cb6/research-notes/records-20261220/SEFA181/Scaled.pdf), [controller proof](https://github.com/elliotglazer/busy-beaver/blob/dd11d06009448125fd3fcaaf51a7d1befcbb5cb6/research-notes/fusion-audits-20261221/FusionController.pdf) and [R. Gutin’s Fusion template](https://github.com/wlad-svennik/notes/tree/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/fusion).

Run the following command from this directory with Python 3.10 or later and assertions enabled. It requires only the standard library.

```sh
python -B -I -S check_sefa178.py
```

The checker rebuilds 356 transitions, reverses the changes to recover the earlier table and layout digests, replays the first 435,488 steps and checks all 4,398 phase lengths against the old table. It also checks 202,816 individual register-mask cases and rejects five transition mutations. The finite checks support the paper proof. The general arithmetic deductions have not been formalized in Lean.

State 178 is the separate halt. The SHA-256 digest of the table with LF line endings is `21e7111d092d6f505f6871a4ac620e866e0b423b8dd2e6a2558f4214d810ec39`. The [manifest](SHA256SUMS) covers all other files in this release. The TeX source takes three passes of pdfLaTeX.
