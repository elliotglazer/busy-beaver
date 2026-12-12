# Ordinary Busy Beaver records, December 12

For a fixed machine size $k$ and theory $T$, the claim here is

$$
 \mathrm{EFA}+\mathrm{Con}(T)\ \vdash\
 \forall b\ \neg\operatorname{Prov}_T(\ulcorner\mathrm{BB}(k)=\dot b\urcorner).
$$

For $B=I\Delta_0+\Omega_1$ one can take $B+\mathrm{Con}(B)$ itself as the metatheory. The papers also exclude proofs of numeral upper bounds. All counts are working states on blank binary tape, with a separate halt label. Entering halt counts as the final move. Each larger fixed size follows by padding.

The [earlier index for all rows](ordinary-bounds-12674.md) and the [first release of December 12](December-12-bounds.md) give the remaining arguments. The italicized conditional bounds in the wiki retain their separate consistency assumptions. The results below use the ordinary consistency of the indicated theory alone.

| Theory $T$ | Prior wiki bound | New $k$ | Argument |
|---|---:|---:|---|
| ZF + a limit club Berkeley cardinal | 516 | [511](lcb511-20261212/machine.tm) | [Proof and replay](lcb511-20261212/README.md) |
| ZF + a Berkeley cardinal | 451 | [450](six-20261212/Berkeley450/machine.tm) | [Proof and replay](six-20261212/Berkeley450/README.md) |
| ZF + DC + a Reinhardt cardinal | 336 | [333](reinhardt-dc333-20261212/machine.tbl) | [Proof and replay](reinhardt-dc333-20261212/PROOF.md) |
| ZF + a Reinhardt cardinal | 287 | [285](six-20261212/Reinhardt285/machine.tbl) | [Proof and replay](six-20261212/Reinhardt285/PROOF.md) |
| ZFC + $I_0$ | 469 | [468](i0-468-20261212/I0-468.tm) | [Proof and replay](i0-468-20261212/PROOF.md) |
| ZFC + $I_3$ | 276 | [275](six-20261212/I3-275/machine.tm) | [Proof and replay](six-20261212/I3-275/PROOF.md) |
| ZFC + a huge cardinal | 411 | [371](huge371-20261212/replay-shared-candidate.tm) | [Proof and replay](huge371-20261212/README.md) |
| ZFC + a Woodin cardinal | 450 | [421](woodin421-20261212/replay-shared-candidate.tm) | [Proof and replay](woodin421-20261212/README.md) |
| ZFC + $0^{\#}$ | 339 | [337](zero-sharp337-20261212/machine.tbl) | [Proof and replay](zero-sharp337-20261212/PROOF.md) |
| ZFC + one subtle cardinal | 315 | [309](subtle309-20261212/replay-shared-candidate.tm) | [Paper and replay](subtle309-20261212/README.md) |
| ZFC + a weakly compact cardinal | 354 | [351](weak351-20261212/machine.tm) | [Proof and replay](weak351-20261212/README.md) |
| NF + CS / ZFC with the finite Mahlo scheme | 181 | [180](six-20261212/CS180/machine.tm) | [Proof and replay](six-20261212/CS180/proof.md) |
| ZFC + a Mahlo cardinal | 352 | [348](mahlo348-20261212/machine.tm) | [Proof and replay](mahlo348-20261212/README.md) |
| NF + AxCount | 170 | [169](six-20261212/AxCount169/machine.tm) | [Proof and replay](six-20261212/AxCount169/proof.md) · [Numerical argument](six-20261212/AxCount169/LOGIC.md) |
| Zermelo set theory | 219 | [212](six-20261212/Z212/Z212.tm) | [Proof and replay](six-20261212/Z212/README.md) |
| Second-order arithmetic $Z_2$ | 245 | [242](z2-242-20261212/g27-l58000283-242.tm) | [Proof and replay](z2-242-20261212/README.md) |
| KP with Infinity | 350 | [338](kp338-20261212/machine.tm) | [Proof and replay](kp338-20261212/README.md) |
| PRA, $I\Sigma_1$, $\mathrm{RCA}_0$, $\mathrm{WKL}_0$ | 235 | [166](pra166-20261212/machine.tm) | [Direct PRA proof and transfers](pra166-20261212/proof.md) |
| SEFA | 305 | [297](sefa297-20261212/machine.tm) | [Proof and replay](sefa297-20261212/README.md) |
| EFA | 187 | [146](pointed-adjunction-20261212/efa/round-efa/release146/machine.tm) | [EFA proof](pointed-adjunction-20261212/efa/round-efa/release146/PROOF.md) |
| $B$ | 217 | [146](pointed-adjunction-20261212/efa/round-efa/release146/machine.tm) | [Proof for B including binary numerals](pointed-adjunction-20261212/b/round-B147/Transfer146.md) |

The [six latest reductions](six-20261212/README.md) bring the total to 21 improved rows out of 24. The [audit](six-20261212/AUDIT.md) and [replay instructions](six-20261212/INPUTS.md) cover all six. The ordinary Zermelo bound is 212. The [conditional bound of 169](six-20261212/AxCount169/LOGIC.md#numerical-consequence) assumes consistency of NF + AxCount.

The [full 24-row search report](Search-20261212.md) includes the unchanged bounds, rejected variants and a faster startup for the 159-state ZF machine.

## What changed

**169, 180, 212, 275, 285 and 450.** The Counting and $I_3$ constructions change the source calculus. The other four change the implementation of the existing proof search. The [comparison report](six-20261212/AUDIT.md) separates the finite checks, the Lean proof of the $I_3$ equation replacement and the paper arguments for the numerical bounds.

**146.** The two bottom rows use the same [135-symbol formula word](pointed-adjunction-20261212/efa/round-efa/release146/formula.txt) as [147](pointed-adjunction-20261212/README.md). Reusing a decoder state in complementary input contexts reduces the count by one. The [reproduction instructions](pointed-adjunction-20261212/efa/round-efa/release146/README.md) and [second replay](pointed-adjunction-20261212/b/round-B147/verify_transfer.py) cover 1,725 instruction contexts and 4,233 legs. The earlier logical proof, interpretability argument and resource bounds are unchanged. The EFA calibration is with ordinary Robinson Q. B only needs the converse on a cut. Neither numerical argument infers two-sided independence of halting from consistency.

**166.** The eleven PRA rules are emitted in a different order. The labels for zero and left projection exchange places. The extra implication now comes last, so choosing the parameters to avoid collision at the top only needs to preserve this constant. The H copy commutes with the second field read because it restores its only shared scratch register. Reassociating the same operation word exposes two further controller merges. The [symbolic verifier](pra166-20261212/verify.py) checks 2,284 instruction contexts, 3,283 returning legs and 358,295 window moves. A [separate numerical check](pra166-20261212/audit166.py) covers 1,000 assignments, 125 selector suites and six renewal samples. Run both scripts with assertions enabled. The proof of the transfer to the three other theories uses a fixed internal consequence of primitive recursive proof reduction to PRA. It requires no claim in EFA of uniform totality for that reduction.

**309.** Interchanging two conjuncts in the subtle-cardinal axiom and reallocating its bound variables gives a shorter printer. The [replay](subtle309-20261212/make.py) checks both the changed formula and the native interpreter, including the first 127 startup frames. It preserves the calibration for one subtle cardinal.

These are paper proofs with finite implementation checks. The counts are upper bounds. The unbounded arguments have no new end-to-end kernel certification.
