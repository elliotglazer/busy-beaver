# The 146-state application to bounded arithmetic

The [146-state table](../../efa/round-efa/release146/machine.tm) has SHA-256 `32b347cec3613ec3f45e45c89ab4fc36eb55c66e2ee5172c1cc220dc82a616a3` in LF form. Its 135-symbol formula word agrees literally with the one in the [147 construction](../../efa/release147/formula.txt). The [independent finite check](B146-receipt.json) replays it using [the 147 checker](../check_three.py). It obtains the same exact blank startup and all unary engine and selector identities, 1,725 reachable instruction contexts, 4,233 controller legs taking 281,257 moves in total, a maximum of 123 moves in any leg, and the same 48 logical checks.

Let $H_{146}$ assert existence of a complete first-halting rectangle of that blank binary table. The finite changes alter the controller trajectories only. The [register resource proof](../three-leaf-resources.md), [logical transfer](../../calculus-syntax/proof.md) and [finite theory interpretation](../finite-U.md) therefore give
$$
 B\vdash H_{146}\to\mathrm{Ref}(Q),\qquad
 \mathrm{EFA}\vdash H_{146}\leftrightarrow\mathrm{Ref}(Q).
$$
Here $B=I\Delta_0+\Omega_1$ with ordinary proofs, unrestricted cuts and shared earlier lines.

Apply the [machine-independent cut argument](../B187.md#a-transfer-lemma-independent-of-the-machine) with $H_{146}$. Then $B+\mathrm{Con}(B)$ proves both $\neg H_{146}$ and the absence of any B proof of $\neg H_{146}$. The [numeral deduction](../README.md) now excludes in that theory B proofs of literal successor-numeral upper bounds or exact values at $\mathrm{BB}(146)$. The [short extraction estimate](../no-B-converse.md#the-relevant-proof-is-small) counts arithmetic commands of the last epoch and uses only fixed window constants. It applies unchanged, so the same [model separation](../no-B-converse.md#a-polynomial-cut) and [binary numeral argument](../Binary-numerals.md) hold for this table. These unbounded results are paper deductions.

Run `python -B verify_transfer.py ../../efa/round-efa/release146/machine.tm ../../../../pa141-20261210` from this directory to replay the [local check](verify_transfer.py) against the earlier word. See also the [EFA proof](../../efa/round-efa/release146/PROOF.md).
