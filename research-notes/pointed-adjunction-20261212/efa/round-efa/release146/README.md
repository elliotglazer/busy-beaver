# EFA and ordinary BB at 146 working states

The [table](machine.tm) uses working states 0 through 145, starts in state 0 on an all-zero two-way binary tape, and counts the transition into terminal state 146. Its SHA-256 with ASCII and LF line endings is `32b347cec3613ec3f45e45c89ab4fc36eb55c66e2ee5172c1cc220dc82a616a3`.

The [paper proof](PROOF.md) with the [syntax and logical transfer](../../../calculus-syntax/proof.md) gives the internal result that EFA plus ordinary Con(EFA) proves that EFA has no proof of a numeral upper bound for BB(146). This improves the previous 187-state witness by 41 states. The new calculus searches for a contradiction in a theory interpreting Robinson arithmetic. Its calibration is with Q. No identification with ordinary inconsistency of EFA inside EFA is used. This is a paper argument supported by executable finite checks. It has no end-to-end proof assistant certification.

## Replay

Use Python 3.11 or later without optimization. In a full checkout point `--donor` at [research-notes/pa141-20261210](https://github.com/elliotglazer/busy-beaver/tree/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/pa141-20261210). The script auto-detects the donor in a full repository checkout. No dependencies outside the standard library and the three pinned donor files are required for the first two commands.

```text
python -B make.py --donor ../../../../pa141-20261210
python -B verify.py --donor ../../../../pa141-20261210
python -B ../../../calculus-syntax/arithmetic.py formula.txt
python -B ../../../calculus-syntax/certificate.py formula.txt
python -B ../../../b/check_three.py machine.tm formula.txt ../../../../pa141-20261210
```

[make.py](make.py) checks the donor after LF normalization, regenerates both outputs in memory from [patch.json](patch.json) and compares them with the local copies. Add `--write` to recreate [machine.tm](machine.tm) and [formula.txt](formula.txt). The five numeric columns in the patch are old state, scanned bit, written bit, signed step and target state. Postfix splice indices are zero-based with the upper endpoint excluded. The last independent checker uses the LF copy of the donor arithmetic source.

[verify.py](verify.py) reproduces these finite results.

| Obligation | Result |
|---|---:|
| Formula word length | 135 |
| Truth valuations of the five matrix slots | 32 |
| Blank startup steps | 11,832 |
| Exterior file sample checks in addition to exact row identities | 8,224 |
| Instruction and window pairs | 1,725 |
| Increment, decrement and halt pairs | 940, 784 and 1 |
| Outward and return legs | 4,233 |
| Total moves in these legs | 281,257 |
| Longest leg | 123 |
| Mutations rejected, including one changed program | 20 |

The separate checker [check_three.py](../../../b/check_three.py) obtained the same 4,233 legs and 281,257 moves, checked 48 logical cases with the extra source slot and found no unused arms. The syntax replay passed 35,084 symbolic steps with 11 goals. It checks representative derivations and templates. The uniform proof transformations, unbounded file induction and elementary scheduling estimates are on paper.

The optional diagnostic `python -B mutations.py --donor ../../../../pa141-20261210` reproduces [mutations.json](mutations.json). On each of 292 arms it flips the write bit, reverses the direction or advances the destination modulo 147. The exterior-row, startup and window tests reject 874 of 876 such variants. The only survivors change the write or direction on entering the terminal. Both changes preserve the halting time and are excluded by the literal table check.

## Matrix variants

Use the [paper notation](PROOF.md). In every listed variant the point test is $y\to r$. Put $R=y\to x$ and $U=(z\to x)\to y$. The released machine is the first row only.

| Working states reached | Matrix $L$ |
|---:|---|
| **146** | $(R\to(U\to C))\to((x\to r)\to C)$ |
| 147 | $(R\to(U\to C))\to((x\to r)\to C)$ |
| 148 | $(U\to(R\to C))\to((x\to r)\to C)$ |
| 149 | $(R\to(((z\to x)\to((x\to r)\to y))\to C))\to C$ |
| 151 and 152 | $(R\to((x\to(r\to y))\to(z\to C)))\to C$ |

Search enumerated implicational matrices by truth table, preserving the gate's two required directions. It priced the resulting postfix words against existing controller fragments and then checked candidate transitions with a complete finite closure. The additional saving over the 147-state version came from rebracketing the complete postfix word and sharing decoder states in complementary input contexts. The search used the PA track’s grammar matcher with an additional constraint that the cold-start path must have a five-link zero chain to the double increment. The release contains a deterministic patch, so replay does not require repeating the randomized search.

## Provenance

This is a modification of the 141-state PA table and its register proof. Retain the [donor credits](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/pa141-20261210/REVIEW.md), including the earlier joint PA team, James Chang for the ZF192 register protocol, H. Hernan Moraldo and Google DeepMind's Cryptids project for the 173-state construction, and the PA184 authors for the arithmetic interface. The positive suppliers build on Jan Łukasiewicz's single axiom and the work of Christoph Wernhard and Wolfgang Bibel. The accompanying [MIT notice](LICENSE-Chang) and [Apache license](LICENSE-Apache) concern their covered antecedents. The matrix, patched controller, proof adaptation and finite checks in this directory are further modifications.
