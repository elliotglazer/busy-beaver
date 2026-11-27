# Independent ordinary-Q lexical normalization review

27 November 2026. Exact reviewed normalized_proof.py SHA256:
5ce312ee3d0cf6543a98e0372dd250093f487a763d69079b908818a81db64c5c.

I accept the ordinary proof transformation and its exact designated endpoints. It preserves the unchanged G verifier, all thirteen rigid EQ/Q axioms, and literal False for an input refutation. It does not prove small live interfaces for the whole output proof.

The map first sorts every original label, including UI terms and all displayed binders, after adjoining 0,1,2,3. Thus those four labels stay fixed. For rank i it uses e(i)=i for i<4 and 2i+2 otherwise; o(i)=8i+7. Both maps are injective and their ranges are disjoint.

Lexical binding counts decide each variable occurrence. A bound occurrence becomes e(i), a free occurrence o(i), and a binder becomes e(i). Repeated binders are handled by counts, not a single unsafe enter/exit flag. Implication is literal-homomorphic. Consequently K/S/Peirce/EF and MP preserve their literal instances. QK copies use the same scope. For V, the original absence of a free x makes normalization of its two copies identical under the added binder. Each rigid arithmetic/equality axiom is closed and uses only fixed labels 0 through 3, so it is unchanged.

For an original UI with binder x, the normalized body under that binder maps its replaceable x occurrences to e(x). The standalone substitution term uses only o labels. These cannot be captured by e binders. An original inactive/shadowed branch stays unchanged. The original free-for equation therefore yields exactly the separately normalized result, not merely an alpha-equivalent formula.

GEN needs the explicit repair. From the designated normalized premise C, generalize o(x), specialize that universal at the variable e(x), apply MP, then generalize e(x). A free o(x) cannot occur underneath an existing e(x) binder in C: such a source occurrence was bound and already mapped to e(x). The singleton specialization is therefore legal, even with shadowing, and its result is literally the normalized source body under x's scope. The four rows reach the exact designated target.

This exposes an important limit. The inserted GEN-repair UI has an o(x) binder and term Var(e(x)). It does not have the e-binder/o-only-term pattern of a normalized original UI. Its intermediate rows are not all in the designated lexical normal form. Any later local-interface theorem must cover these repair rows separately. Iterating the normalizer is not a proof that they disappear. q183 acknowledged this qualification.

The construction emits at most four rows per original row and uses a polynomial syntax scan/sort plus explicit earlier-root maps. Its source totality and local checker invariant are B-feasible. This is a supplied-proof transformation, not a unary refutation finder.

Independent executable checks are in check_normalizer_independent.py and normalizer-independent.json. They use a separate recursive lexical mapper and substitution/capture checker. All thirteen rigid heads and 283 generated legal UI/GEN proofs passed the unchanged ordinary checker; seventeen candidate substitutions were independently rejected for capture. The suite rejects a capturing source UI, a forward source MP and a corrupted repair-UI annotation. A 104-bit original GEN label exercises mixed free and bound occurrences and records the swapped-namespace repair explicitly. These finite checks support the stated proof cases and do not substitute for the uniform argument.

The script uses its own file's parent/sibling layout, so a publication-checkout rerun imports archived sources rather than the live working tree.
