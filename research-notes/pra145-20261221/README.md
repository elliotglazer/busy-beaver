# Primitive recursive arithmetic in 145 states

The [binary machine](machine.tm) improves [PRA147](https://github.com/elliotglazer/busy-beaver/blob/6993a91b098d4bf5f048a7101c46d5960abc83ec/research-notes/records-20261220/PRA147/PRA147.pdf) by two working states. The [paper](PRA145.pdf) ([TeX](PRA145.tex)) proves in EFA that blank-tape nonhalting is equivalent to ordinary consistency of PRA. Proofs may use unrestricted cuts.

For each of PRA, $I\Sigma_1$, $\mathsf{RCA}_0$ and $\mathsf{WKL}_0$ separately the numerical conclusion is

$$
\mathrm{EFA}+\mathrm{Con}(T)\ \vdash\ 
\forall n\ge 145\ \forall b\ 
\neg\mathrm{Pr}_T\bigl(\ulcorner\mathrm{BB}(\dot n)\le\dot b\urcorner\bigr).
$$

It follows that there is no proof of any numerical exact value in the indicated theory. This is a paper argument. The consistency assumption for each row concerns that theory. The transfer for the stronger theories uses [Friedman and Sieg’s conservation theorem](https://sgslogic.net/t20/papers/hilbert/node4.html) inside the object theory.

## How the saving works

The three programs all have 140 symbols. The intermediate program reverses the order of a discriminator’s two tested inputs and uses only positive labels in the iterator base. In particular the inequality branch must return the inner first coordinate. The old implementation would fail on successor. Transport of equality through zero uses the positive iterator at 1.

Moving the first rule past the next five then brings the cost down another state. The physical order is 2, 3, 4, 5, 6, 1, 7, 8, 9. The numbers shown next to the words in the paper are the original rule numbers. The guarded last row stays last, and the search discards its last output in each sweep. This table has 93 retained states, 51 decoder states and one comparison state. It starts at 0 and halts at 145.

## Reproduction

Use Python 3.10 or later with assertions enabled. Both scripts run offline in this folder.

```sh
python -I -B -S check_pra145.py .
python -I -B -S verify.py
```

* [Controller replay](check_pra145.py) rebuilds the layout and the program, verifies all transitions and checks startup, file operations and control flow. See the [audit and clock estimates](audit.md).
* [Independent replay](verify.py) checks the paper against a reverse parse, executes the table against a second instruction assembly, retains individual positivity masks and tests the discriminator on 32,768 triples.
* The [intermediate evidence](PRA146.zip) contains the four files for PRA146. For direct comparison extract it and pass the resulting `PRA146` directory as a final argument to either command. The [logic review](logic.md) and [transfer review](transfer.md) address the two rule changes before permutation. The [audit](audit.md) checks the permutation, including its effects on startup and the command compiler.
* [Program](word.txt) · [Signed layout](selected.layout) · [Replay data](replay.json) · [LF manifest](SHA256SUMS)

The derivation uses [Gutin’s Fusion design](https://github.com/wlad-svennik/notes/tree/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/fusion), the [controller proof](../fusion-audits-20261221/FusionController.pdf), the preceding PRA paper, and the [LT164 finite diagrams and unrestricted proof reduction](https://github.com/elliotglazer/busy-beaver/blob/2c0f7ee79d7db21385360dde2bff2daa8ef43c1f/research-notes/lt164-20261219/LT164.pdf). No formal verification of the unbounded reductions is claimed.
