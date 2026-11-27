# Independent companion review: beta histories and representation scope

27 November 2026. This additive note supplements HISTORY-ENCODING-AUDIT.md. It accepts the stated mathematical recodings, not a new calibrated machine.

## Reviewed pins

- q218-interface-20261127/LITERAL-HISTORY-ENCODING-AUDIT.md: 3a2382eb336777b17da45330a00f9127f91fd5c25cb69d2698aad9700e273738.
- q218-interface-20261127/beta_transition_checks.py: 4a0b54eda735b1dc0bc9241bec5c2787b8275380fa010b6a286f2f69631b4f61.
- q218-baseline-20261127/MACHINE-ENCODING-AUDIT-v2.md: b18fdd42262cbf7ed0f00b9ce661ed73769984fe815e9ee636357d5dab3d3546.

## Accepted arithmetic lemma

For fixed alphabet 0,...,a, a remainder-beta stream beta(b,c,j)=b mod(1+(j+1)c) whose last entry is a halting transition ID absent from the earlier entries has length at most max(a+2,2((a+1)|b|+1)), up to the separate empty-stream convention. This is a first-halt lemma; arbitrary constant prefixes do not satisfy its premise.

For b>a and c>0, each relevant modulus divides J=product over h=0,...,a of (b-h). At r=(a+1)|b|+1, use only the r moduli with indices r,...,2r-1. The cleared-denominator finite-difference identity implies their product divides J*c^(r-1)*(r-1)!. Each modulus is coprime to c, so their product divides J*(r-1)!. Comparing the product with product(r+j), j=1,...,r, gives J>=2^r. This contradicts J<=b^(a+1)<2^((a+1)|b|).

All products and finite-difference proof arrays have polynomially many bits in the supplied b,c because only r=O(|b|) terms are constructed. No product of the initially alleged numerical length t is assumed to exist. B's fixed smash capacities and bounded induction therefore suffice. When b<=a the residues are eventually constant after at most a+1 positions; a first final halt cannot be delayed in that constant tail. For c=0 the stream is constant from the start.

The same identity applied to r+1,...,2r proves that a positive c divisible by every integer through t forces t=O(|c|+1). This header therefore supplies the length capacity even for beta lists of ordinary, feasibly decoded numerical configurations. Such a header is available when constructing a beta code by CRT from a supplied explicit list, but it must be required or established for arbitrary incoming certificates.

The peer checks were rerun against the pinned physical source: 208 progression-identity/divisibility cases, 1798 CRT streams, and 3083 raw first-halt prefixes passed with exit status 0. These finite tests supplement the preceding argument; they do not replace its B formalization.

## Representation conclusions

Marked rectangular histories, marked explicit per-step event logs, and the finite-alphabet beta first-halt streams above give B-equivalent existential halting predicates. Ordinary numerical-configuration beta with the stated divisibility/length guard also permits the bounded replay. The comparison assumes the fixed conventional configuration decoding, not an arbitrary expensive or nonstandard interpretation of each entry.

No comparison for unguarded beta lists of arbitrary numerical configurations has been proved in this audit. Nor do constant-prefix examples prove that their first-halting statements are inequivalent. This distinction is present in both reviewed companion notes and is necessary.

The literature reference is concrete: Buss, First-Order Proof Theory of Arithmetic, section 1.2.8(m)-(o), printed pp.92-94, uses a base-four delimiter string and calls its entry selector beta. Thus not every occurrence of the name beta refers to CRT remainders. This source's delimiter convention pays for each entry. The initial companion draft's section number 1.2.3 was corrected to 1.2.8 in v2.

https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf#page=14

The general Parikh conclusion is unchanged in its proper scope: from a bounded halting certificate whose duration is B-provably polynomial in its code length, a B-certified ordinary-refutation-to-halting implication forces polynomial physical duration in ordinary refutation bit length. Neither the name 'history' nor standard-model equivalence alone supplies that duration bound.