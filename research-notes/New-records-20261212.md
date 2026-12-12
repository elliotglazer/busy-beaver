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
| ZFC + one subtle cardinal | 315 | [309](subtle309-20261212/replay-shared-candidate.tm) | [Paper and replay](subtle309-20261212/README.md) |
| PRA, $I\Sigma_1$, $\mathrm{RCA}_0$, $\mathrm{WKL}_0$ | 235 | [166](pra166-20261212/machine.tm) | [Direct PRA proof and transfers](pra166-20261212/proof.md) |
| EFA | 187 | [146](pointed-adjunction-20261212/efa/round-efa/release146/machine.tm) | [EFA proof](pointed-adjunction-20261212/efa/round-efa/release146/PROOF.md) |
| $B$ | 217 | [146](pointed-adjunction-20261212/efa/round-efa/release146/machine.tm) | [Proof for B including binary numerals](pointed-adjunction-20261212/b/round-B147/Transfer146.md) |

## What changed

**146.** The two bottom rows use the same [135-symbol formula word](pointed-adjunction-20261212/efa/round-efa/release146/formula.txt) as [147](pointed-adjunction-20261212/README.md). Reusing a decoder state in complementary input contexts reduces the count by one. The [reproduction instructions](pointed-adjunction-20261212/efa/round-efa/release146/README.md) and [second replay](pointed-adjunction-20261212/b/round-B147/verify_transfer.py) cover 1,725 instruction contexts and 4,233 legs. The earlier logical proof, interpretability argument and resource bounds are unchanged. The EFA calibration is with ordinary Robinson Q. B only needs the converse on a cut. Neither numerical argument infers two-sided independence of halting from consistency.

**166.** The eleven PRA rules are emitted in a different order. The labels for zero and left projection exchange places. The extra implication now comes last, so choosing the parameters to avoid collision at the top only needs to preserve this constant. The H copy commutes with the second field read because it restores its only shared scratch register. Reassociating the same operation word exposes two further controller merges. The [symbolic verifier](pra166-20261212/verify.py) checks 2,284 instruction contexts, 3,283 returning legs and 358,295 window moves. A [separate numerical check](pra166-20261212/audit166.py) covers 1,000 assignments, 125 selector suites and six renewal samples. Run both scripts with assertions enabled. The proof of the transfer to the three other theories uses a fixed internal consequence of primitive recursive proof reduction to PRA. It requires no claim in EFA of uniform totality for that reduction.

**309.** Interchanging two conjuncts in the subtle-cardinal axiom and reallocating its bound variables gives a shorter printer. The [replay](subtle309-20261212/make.py) checks both the changed formula and the native interpreter, including the first 127 startup frames. It preserves the calibration for one subtle cardinal.

These are paper proofs with finite implementation checks. The counts are upper bounds. The unbounded arguments have no new end-to-end kernel certification.
