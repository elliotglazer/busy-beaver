# Independent review of three Q normalization lemmas

19 November 2026. Root reviewed q/astra62/PROJECTION.md, PALETTE.md, PRUNING.md and the corresponding projection/pruning code against q/ordinary_q_checker.py. The metatheory remains B=I-Delta0+Omega1, and the target remains ordinary H_Q/G inconsistency.

## Local annotations

The projection argument passes. In a valid UI conclusion, the first free source occurrence of the substituted variable determines the entire substitution term from the target tree. If there is no free occurrence, Zero is a valid replacement annotation. Shadowing must stop descent at the matching binder, and the final original substitution checker is essential to check all other occurrences and the free-for condition. The implementation performs both operations. This is an exact local-axiom projection, not an enlargement of the accepted formulas.

All other local annotations are empty or chosen from the fixed equality/Q arrays. Each recovered UI term is a target subtree. Thus the annotation-size estimate in PROJECTION.md follows with a fixed additive framing allowance. Removing duplicate conclusions at their first occurrence preserves backward references after redirection; this is a separate transformation, not an assumption that the proof was initially a tree.

## Local variable palettes

The all-injective-images saturation invariant in PALETTE.md passes. Fixing labels0 through3 preserves the literal finite equality/Q axioms. An injective relabeling of all variable and binder occurrences preserves equality tests, shadowing and capture conditions. In MP, an injection already assigned to the conclusion extends to the major implication because the palette has room for every distinct non-fixed label in that major. The restrictions then give compatible images of both earlier premises. It is unnecessary to choose one global relabeling for the whole proof, and doing so could lose this bound.

The hypothesis w(p)<=C|N+2|, with N=|p| and binary length bars, is essential. It bounds all candidate formula codes and map vectors by a fixed polynomial in N at the bit-string level. Under that hypothesis, finite saturation and first-activation proof extraction have polynomial-size histories. The use of B is justified by bounded scans and bounded induction after bounding arrays with a fixed iterate of its smash-equivalent function. This argument supplies no unconditional logarithmic bound on w(p).

## Support pruning

The flag equations preserve each ordinary inference. Child-to-parent propagation ensures that a demanded descendant cannot survive beneath a deleted root. Pointwise identification of identical occurrences preserves literal matching across shared MP uses, GEN, and repeated schema metavariables. Fixed arithmetic and equality axioms retain all their nodes; logical schema skeletons retain the nodes needed by the original checker.

The asymmetric UI edge from the target-term root to the source-variable flag is necessary for the proof of the local transformation. If the source variable disappears, that edge forces the inserted target root to disappear too, yielding Zero on both sides. If it remains, the target and annotation flag identifications give the same pruned term. Removing a subtree cannot expose new free variables, and the set of labels in the pruned annotation is a subset of the old set. The old free-for condition therefore suffices for every surviving insertion. A shadowing binder is handled by whole-subtree identification.

These observations prove the exact ordinary substitution relation after pruning. The last formula False remains False. The construction uses polynomially many node occurrences and alignments, and directed reachability computes the required closure in polynomial time. The code's reference ordering agrees with the checker: MP annotation names the major before the minor.

Root independently generated40 proofs with shared MP, GEN, nonvacuous and shadowed UI, large numeric labels, and opaque logical subformulas. The original checker accepted all6,120 input rows and all618 retained rows. Every example became shorter in encoded bits; a second pruning also produced a valid proof. See q-support-pruning-independent.json for pinned code hashes and per-example measurements. These are theorem prefixes, not alleged standard refutations of Q. The examples supplement the local-inference argument and do not prove general compression.

## What is and is not established

All three lemmas pass independent conventional review in the scopes just stated. They improve ordinary-proof normalization without changing the consistency predicate. Together they give a conditional small-width search bound for inputs meeting the stated structural bound.

They do not prove that every ordinary Q refutation has such small width, establish the dictionary coverage theorem, construct a literal machine, or give a190-state count. In particular, polynomial-time pruning alone does not imply a polynomial-time proof search from only a length budget. The existing obstruction to dense numeric proof enumeration remains in force.

## Subsequent review of the tagged-spine obstruction

Root also reviewed SPINES.md. Its counting argument is valid for the stated family of transformed theorem proofs. Build an implication spine from d choices between two distinct fixed closed Q axioms, then eliminate that spine by MPs referencing the corresponding fixed axioms. Each elimination forces the next implication root; the fixed-axiom references force its entire antecedent. Thus the d-bit choice word remains recoverable after pruning. Variable palettes cannot change the fixed labels, and all relevant binders were nonvacuous. The original proofs have O(d^2) encoded bits and there are2^d distinct forced spines.

For fixed c,k, the union of all dictionary outputs at integer phases m<=(|p|+2)^c, with at most m^k entries per phase, has only polynomially many entries in d. It cannot contain all those spines for large d. This independently confirms that applying these normalizers and listing all their demanded formulas cannot prove the desired general polynomial dictionary bound.

Every example proves the same short theorem0=0, which has a different short proof. The family consequently does not refute the existence of a better proof-replacement transformation, the existential refutation-width hypothesis, or every B-qualified machine. Those stronger conclusions are not accepted here.
