# Two alternating reads for ZF

This [binary machine](machine.tm) **ties R. Gutin’s 145-state result**. The change is to the first of his eight rules. The first word drops from 55 to 39 symbols and the whole list from 165 to 149. Those are program lengths. Each layout needs 51 decoder labels, 93 retained labels and a comparison state.

The [paper](TwoReads.pdf) ([LaTeX](TwoReads.tex)) proves the exclusion of every numerical upper bound on ordinary BB at sizes 145 and above. For ZF and ZFC the metatheory is EFA + Con(ZF). For predicative NBG with global choice it is EFA + Con(NBG). The unbounded arguments here are paper proofs. The upstream Lean replay concerned Gutin’s original files.

The old storage rule computes a nested read twice. The new rule passes the input itself on the left and uses a shorter key. In the printer a table answers with a finite word of self-maps. Two words are evaluated alternately. In the model proof a subset test quantifies over preimages in a fixed field. The changes are proved in §§2–3. Section 4 gives the separate implementation argument. The shorter program has 61 distinct internal subtrees including the header, exactly as before. Both layouts save ten states by making different subtrees share a decoder label.

## Checking the files

Use Python 3.10 or later from this directory with assertions enabled. Each command works offline.

```sh
python -I -B -S verify.py
python -I -B -S check_zf149.py .
python -I -B -S test_mutations.py
```

The [first checker](verify.py) expands all eight words, compares the actual tape and instruction flow, and reconstructs the signed routing. The [second checker](check_zf149.py) independently replays the files and supports optional comparisons to the [original](https://github.com/wlad-svennik/notes/tree/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/fusion/machines/ZF145). The [review](audit.md) gives parameters, counts and negative tests. The [word](word.txt) interchanges the two unrestricted variables only in the first row. The [layout](selected.layout) specifies the decoder. All transition data are provided, so no optimization run is required to check the result.

This proof uses the [controller](../fusion-audits-20261221/FusionController.pdf) and [set theory argument](../fusion-audits-20261221/ZF145.pdf) from the audit of [Gutin’s Fusion construction](https://github.com/wlad-svennik/notes/tree/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/fusion). The [manifest](SHA256SUMS) covers LF files.
