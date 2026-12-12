# Ordinary Busy Beaver bounds, December 12

The table below updates three rows of the [earlier proof index](ordinary-bounds-12674.md). All other rows, the extra assumptions for the italicized entries and the [earlier table checks](ordinary-tables-12674.md) for the unchanged constructions retain their stated scope.

Let $B=I\Delta_0+\Omega_1$. The bound for a fixed $k$ means that the displayed metatheory proves

$$
\forall b\ \neg\operatorname{Prov}_T(\ulcorner\mathrm{BB}(k)=\dot b\urcorner).
$$

Here $b$ is a numeral value and provability is ordinary first-order provability with unrestricted cuts. A proof of a numeral upper bound is excluded too. Count working states, with a separate halt label, on a blank two-way binary tape. Padding applies to each larger fixed size.

| Theory $T$ | Previous | $k$ | Metatheory | Evidence |
|---|---:|---:|---|---|
| PRA, $I\Sigma_1$, $\mathrm{RCA}_0$, $\mathrm{WKL}_0$ | 235 | [172](pra172-20261212/machine.tm) | $\mathrm{EFA}+\mathrm{Con}(T)$ | [Proof](pra172-20261212/proof.md) and [checks](pra172-20261212/Audit.md) |
| EFA | 187 | [147](pointed-adjunction-20261212/efa/release147/machine.tm) | $\mathrm{EFA}+\mathrm{Con}(\mathrm{EFA})$ | [Proof](pointed-adjunction-20261212/efa/release147/PROOF.md) and [checks](pointed-adjunction-20261212/Audit.md) |
| $B$ | 217 | [147](pointed-adjunction-20261212/efa/release147/machine.tm) | $B+\mathrm{Con}(B)$ | [Successor numerals](pointed-adjunction-20261212/b/README.md), [binary numerals](pointed-adjunction-20261212/b/Binary-numerals.md) and [checks](pointed-adjunction-20261212/Audit.md) |

The 172-state machine implements a direct PRA equational calculus. The other three theories use a proof transformation back to PRA for inconsistency, formalizable in the object theories. The EFA proof that a particular literal history would supply a refutation only needs elementary operations.

The [147-state construction](pointed-adjunction-20261212/README.md) gives both arithmetic rows at the bottom. Its calibration with Robinson Q depends on the base arithmetic. EFA proves the full equivalence, while B proves the implication from a supplied halt to a Q-refutation and admits a [countermodel to the other implication](pointed-adjunction-20261212/b/no-B-converse.md). The numerical proof uses only consistency and the stated proof coding. It makes no inference from consistency to the exclusion of a proof of the false existential halting statement.

The evidence is a set of written arguments supported by executable tests. No claim of minimality or end-to-end proof-assistant verification is made. These results concern the ordinary step-count function only.

The [intermediate 175-state implementation](pra175-20261212/proof.md) and [its review](pra175-20261212/Audit.md) are included for comparison. It uses a shorter iteration base and a normalization argument. The 172-state machine restores the original base and saves states by changing the order in which the formulas are emitted.
