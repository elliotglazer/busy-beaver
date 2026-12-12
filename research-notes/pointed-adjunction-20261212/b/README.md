# A 147-state bound over bounded arithmetic

Let $B=I\Delta_0+\Omega_1$. Use the [ordinary proof conventions](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/machines/b-bb100000-20261127/B-ORDINARY-PRESENTATIONS.md), including unrestricted cuts. The [binary machine](../efa/release147/machine.tm) has 147 working states and a separate halt label 147. It starts in state zero on the blank two-way tape. Let $H$ denote the existence of a complete first-halting rectangle for this machine, $\Box$ ordinary B-provability, and $\mathrm{Ref}(Q)$ existence of an ordinary Robinson Q refutation.

**Theorem.** In $B+\mathrm{Con}(B)$ one proves all three statements below.

* The machine never halts.
* B has no proof that the machine never halts.
* No B proof ends in an upper bound or exact value for $\mathrm{BB}(147)$ with a literal successor numeral.

The last claim is uniform over supplied proof codes, testing the final numeral as a string. It gives the same result for each fixed larger state count by padding. The argument needs the written bound to pay for the simulation, so it makes no claim for arbitrary compressed number terms. It also makes no claim about excluding a B proof of halting from consistency alone. The no-proof assertion for exact values implies consistency back in B by explosion at the numeral zero.

## Proof

1. The [implementation](../efa/release147/PROOF.md) and [resource argument](three-leaf-resources.md) turn an accepting history into a native derivation inside B. The [finite relational interpretation](finite-U.md) prints an ordinary Q refutation, which also yields an ordinary B refutation. Thus $B\vdash H\to\mathrm{Ref}(Q)$ and $B\vdash H\to\Box\bot$.
2. The [three-scheme proof](../calculus-syntax/proof.md) turns any Q refutation into a native derivation, with fixed-height elementary bounds. The [scheduler estimates](three-leaf-resources.md) and the implementation give $\mathrm{EFA}\vdash\mathrm{Ref}(Q)\to H$. In particular EFA proves the equivalence.
3. Apply the [machine-independent nested-cut argument](B187.md#a-transfer-lemma-independent-of-the-machine) to the second implication. It yields $B\vdash\Box\neg H\to\Box\bot$. By consistency, in $B+\mathrm{Con}(B)$ we now have both $\neg H$ and $\neg\Box\neg H$.
4. Apply the [numeral argument](B187.md#the-numeral-conclusion) to this particular table. Given a proof of a bound with final successor numeral $n$, the number of moves $n$ is at most the proof bit length. B can construct the prefix and a B proof of survival through $n$ moves using polynomially many bits. Append the specialization of the alleged bound and use determinism to get a B proof of $\neg H$, a contradiction.

The restriction to a cut in step 3 matters. The [separation argument](no-B-converse.md) constructs a model of $B+\mathrm{Ref}(Q)+\neg H$. Its short-proof estimate depends on the scheduler of this machine. The [parallel result for 187](../arithmetic/Separation-187.md) uses a different estimate.

## Replay

Use Python 3.11 or later with assertions enabled from this directory. Replace `ROOT` by the path of a full repository checkout with LF line endings. Only the older 187 replay needs Node.js.

```text
python -B check_three.py ../efa/release147/machine.tm ../efa/release147/formula.txt ROOT/research-notes/pa141-20261210
python -B check_separation.py 1048576
python -B check_b187.py ROOT
```

The [147 receipt](B147-receipt.json) records the complete reachable controller check, including both test outcomes, 1,725 contexts, 4,233 legs and 48 truth assignments. The recurrence regression checks the first 1,048,576 cursors, with maximum positive path length 12 and maximum consecutive slow length 3, and verifies the parallel 187 prefix inequalities on the same range. The [187 receipt](B187-receipt.json) includes the historical register and physical checks, the list model and the gate cases. The unbounded statements above are paper proofs. The finite checks do not certify the uniform translations in a proof assistant.


## Shorter numeral conventions

The [finite consistency argument](Binary-numerals.md) also excludes binary numeral bounds, without simulating the duration written in binary. Its [independent review](../calculus-syntax/Binary-audit.md) extends the argument to all explicit closed terms built from zero, successor, addition and multiplication. Neither result allows arbitrary sharing of subterms.
