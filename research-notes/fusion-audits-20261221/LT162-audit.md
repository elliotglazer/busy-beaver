# LT162 audit, 21 December 2026

## Result

Write $T=I\Sigma_1+\mathsf{LT}$, with $\mathsf{LT}$ the unboundedness of the first-row periods of the classical Laver tables. Let $M$ be R. Gutin's LT162, with 162 working states, blank binary tape and a distinct halt. For each $n\ge162$, the assertion $\mathrm{BB}(n)\le m$ means that there is no $n$-state machine and first-halting history longer than $m$ steps.

The supplied proof gives, in EFA with ordinary $\operatorname{Con}(T)$, uniform exclusion of every $T$-proof of a numerical upper bound. The converse over EFA follows by explosion. The proof uses these two distinct facts.

* EFA proves that consistency of $T$ implies divergence of $M$.
* There is a fixed $T$-proof that divergence implies consistency of $T$. It can be appended syntactically to a purported proof of an upper bound after the corresponding finite nonhalting prefix is verified.

Over EFA, divergence is equivalent to consistency of $U=\mathsf{PRA}(q)$, with full relative primitive recursion, quantifier-free induction in the expanded language and the two least-witness laws. The equivalence with consistency of $T$ holds over PRA. Subject to consistency of $T$, the reverse implication from divergence to consistency of $T$ cannot be lowered to EFA by the separation result in §7 of the older paper.

## Sources and comparison

* [Gutin's wiki-linked LT162 release](https://github.com/wlad-svennik/notes/tree/fd878aad2ab6c8427c84cf23aa7f8e18d1384426/lt-bb162) and [the later inspected checkout](https://github.com/wlad-svennik/notes/tree/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/lt-bb162) have the same 25 files. All 25 additions in the first commit's patch matched the later contents after normalizing CRLF to LF. The later Git subtree is `ce2b7e664ac1737d2630515e880efd8b7b8c59d9`, and the manifest in both is blob `2a0d7852c76500bb4f8a819854a148efb035ae43`.
* [Glazer's LT164 paper and evidence](https://github.com/elliotglazer/busy-beaver/tree/2c0f7ee79d7db21385360dde2bff2daa8ef43c1f/research-notes/lt164-20261219) supply the starting consistency theorems. The checked LT164 source and evidence archive match the [published SHA-256 manifest](https://github.com/elliotglazer/busy-beaver/blob/2c0f7ee79d7db21385360dde2bff2daa8ef43c1f/research-notes/lt164-20261219/SHA256SUMS).
* The canonical SHA-256 digests of the new table, word file and site list appear in Appendix A of `LT162.tex`. They refer to LF Git objects. The independent checks below accept a Windows CRLF checkout and normalize line endings in memory.

## What changed

In row 1 both occurrences of the old name $J_c[c]$ become $T_c[0]$. The witness is still shared for every value of $b$. All other rows, guards, seed and detachment agree. The program drops from 219 to 217 letters. Its row code drops from 2,778 to 2,766 counter sites. The binary table uses a newly packed 69-state decoder and 93 retained states.

Section 3 gives a direct proof translation. Translate points, labels and formulas in separate columns. Send the old label $J_c$ to a map constant on positive inputs whose value is the new witness for the translated action. Only positive-point congruence is needed. The old witness argument is positive because $c>0$. The two positivity guards in row 11 keep the odd label for pointwise pairing disjoint from the exceptional sections and constants. The only rule whose image needs a derivation is row 1.

For the upper direction the finite parameter context includes $w_c$ from index $T_c$ onward. The action at $T_c$ iterates on genuine pairs and returns $w_c$ outside their range. The arithmetic pairing is positive. Hence the literal input zero gives the required witness. Since $c<T_c$, no circular choice is involved. At zero label the original decoder remains in force, including the base instance of row 6.

## Independent replay

Use Python 3.10 or later with assertions enabled. Supply the Gutin release directory and the LT164 evidence ZIP, without executing or extracting code from either. Run from the directory holding the new paper and scripts.

```text
python -B verify_delta.py lt-bb162 LT164-evidence.zip LT162.tex
python -B verify_translation.py lt-bb162 LT164-evidence.zip
```

The first check passed all 24 manifest entries, 11 exact postfix expansions and 324 transitions. It recognized every one of the 2,904 submitted counter sites from the forward edges of the transfer, split, packing and control fragments. The 4,266 routes, including both branches at every test, gave maximum window length 333, one halt route, and 43, 2 and 3 forced empty tests of $L,C,O$ respectively. It checked the file selectors, thirteen local tiles and the alternative endpoint of the installation tile. Both printed listings match the verified artifacts.

The exact cut is after 432,506 moves in state 127 with displacement −10, address 342, padding 444 and 581 ones. The first issue is at site 2855, address 8534. Installation is at site 2887, address 36. The ten launch blocks have 110 outputs and minimum 28, including among the 108 retained. The shift turns the header 993 into 994 and the tail 49 into the packed list with entries six and two. The final pop uncovers two and an immediate reset consumes it before observation. This starts the regular epoch at cursor two with bottom three.

The second check treats the positive images of each raw parameter in point and label roles as separate uninterpreted symbols. It splits the zero cases of $a,b$, enforcing $c>0$ and the last-row guard. It verified 38 literal row images and four first-row cases. Each first-row certificate replays 142 target row instances followed or interspersed with 175 detachments, for 317 lines in total. These checks concern local templates. Induction on arbitrary proofs and the elementary size bounds are supplied in the paper.

## Transfer and boundaries

The transfer uses the fixed $T$-proof of consistency of $W=\mathsf{ZFC}+\mathsf{WA}_0$ from LT164 §8, specifically the bounded Separation and pure Replacement presentation of [Hu, §2](https://hexagonmath.org/pdf/2612.03816v1). The weak-base step uses the finite-diagram and trial companions from the LT164 archive, including `InternalTransfer.tex`, Lemmas 2–4, and [first-order conservation of weak König's lemma](https://www.math.uchicago.edu/~drh/Papers/Papers/rm.pdf#page=120). Hu's comparison over PA by itself does not justify the change of base to $I\Sigma_1$.

Section 8 uses an arithmetic-preserving set model for all five extensions. With $\kappa=\operatorname{crit}(j)$, $\lambda=j(\kappa)$ and $\theta=j(\lambda)$, the seed $j''A$ for $A\in V_\lambda$ gives $\kappa$-complete measures witnessing supercompactness of $\kappa$ in $V_\lambda$. Pure elementarity then gives supercompactness of $\lambda$ in $V_\theta$. The distinct seed $j''\lambda$ gives the measure witnessing hugeness of $\kappa$ there. The model $V_\theta$ also has a Woodin, a subtle and a weakly compact cardinal and satisfies the existence of $0^\#$. All required restrictions of $j$ to sets are available by bounded Separation. The numerical transfer uses only the upper halves of the answers, which are $\Pi^0_1$.

The hypothesis for all these numerical exclusions is ordinary $\operatorname{Con}(T)$. For the separate two-sided independence conclusion about $W$, the paper assumes arithmetic 1-consistency of $W$. It gives no bound for $\mathsf{ZFC}+\mathsf{I3}$, which proves $\mathsf{LT}$ and can verify divergence of this machine.

## Scope of verification

The computer checks do not establish the unbounded simulation, the arithmetic proof translations or the set-theoretic reflection theorem. Those arguments are written mathematics with explicit dependencies on the cited releases. No end-to-end proof-assistant certificate or optimality claim is supplied. The PDF was built from the new amsart source with resolved references and visually checked, including the full transition table.
