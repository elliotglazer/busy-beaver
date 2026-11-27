# Reverse reading of the repaired descent calculus

19 November 2026. Independent root review of the abstract twelve-row calculus and pa/astra62/descent_check.py. Read together with pa-ground-substitution-review.md and pa-predecessor-counterexample-review.md. The statements here concern finite syntactic proofs, not a truth predicate for PA.

## Accepted syntax

The ground signature is K,S,zero,succ,add,mul,eq,false,imp,mu. The last symbol has type (n->o)->n and receives the predecessor-counterexample interpretation. Each K/S occurrence has a fresh instance of its usual simple type. The other symbols have their fixed monomorphic signatures. An axiom command supplies exactly the schema variables occurring in its selected row and only ground terms as their values. The repaired checker enforces this restriction. Its legacy type-checker signature also lists all, but all cannot enter an accepted ground term through this interface.

All accepted lines have type o. Modus ponens compares literal trees; conversion supplies a location for one contraction or expansion of K or S. Thus type inference may choose different hidden types on different lines, but every line has a finite simple typing.

## Why those hidden choices do not change the reading

Expand K as lambda x.lambda y.x and S as lambda f.lambda g.lambda x.f x (g x), using de Bruijn binders. Leave the arithmetic and logical constants inert. Untyped beta confluence makes the normal form of this expanded erased expression unique, independently of the particular admissible typing. Typed normalization supplies its existence. At a fixed base result type, the remaining typed structure can be recovered from the erased normal form and the fixed constant signatures.

For this signature the recovery is especially concrete. In a context of natural-number variables, a base-type normal expression has a variable or a fixed constant at its head. Variables are unapplied. Arithmetic constants, equality and implication take their prescribed first-order arguments. Only mu has a functional argument, of type n->o. Read a lambda argument by introducing one natural-number variable and reading its body. If the argument is neutral, eta-expand it by that fresh variable. The only neutral n->o head available here is equality with one argument already supplied. There is no surviving variable of a functional type, because no fixed constant introduces one. Structural induction gives a unique first-order skeleton with predicate-valued binders only at mu.

Consequently repeated schema parameters of the required type have the same reading; the antecedent in MP has the same reading on both lines; and a contextual SK conversion leaves the reading unchanged. In particular no imp occurrence can acquire the role of equality or a predicate merely because an erased K/S occurrence received another type. This argument depends on the fixed signatures and would not justify arbitrary polymorphic extra constants.

## Normalization bounds available inside PA

An independently checked primary reference is Nguyen, *Simply typed convertibility is TOWER-complete even for safe lambda-terms*, LMCS20(3),2024, sections1.3 and2.1: https://lmcs.episciences.org/14215/pdf. Its normal-form reconstruction observation and complete-development argument apply after adding inert monomorphic constants and a second base type. Each complete-development pass lowers the maximum redex degree and has at most exponential size growth. Therefore finitely many passes, bounded by the supplied type degree, give a primitive-recursive normalization algorithm.

For the present internal proof, infer finite types with an occurs check, replace residual type variables by n, and compute their maximum degree h. A tower bound iterated h times is primitive recursive. Type substitution, complete development and the degree-decrease induction are finite syntactic constructions that PA proves correct by ordinary induction. Confluence uses the finite parallel-reduction substitution and joining lemmas. No assertion that PA can uniformly decide arithmetic truth enters this proof, and no feasible bound in B is claimed.

## Eliminate the predicate operator by its graph

For an already translated arithmetic predicate phi(x,z), use the graph

    D_phi(z,y) :=
      ((not phi(0,z) or forall x phi(x,z)) and y=0)
      or
      (phi(0,z) and not phi(S(y),z)
        and forall x<S(y) phi(x,z)).

PA proves that exactly one y satisfies this formula. If phi(0,z) fails or there is no counterexample, y=0 is forced. Otherwise PA's least-number principle supplies the least positive counterexample m, and the predecessor theorem supplies the unique y with S(y)=m. This is a proof template into which any particular finite phi is substituted.

Translate natural terms by their value graphs and formulas recursively. At a mu occurrence first translate its predicate body, then use the displayed graph. At an atomic equality introduce values for both terms and compare them. Translate implication and falsity structurally. Induction on the finite expression gives PA derivations of existence and uniqueness for all term values. Nested mu occurrences are eliminated from the inside out.

The graph is extensional in its predicate: a proof of forall x(phi(x,z)<->psi(x,z)) gives a proof of D_phi(z,y)<->D_psi(z,y) by its displayed definition. Together with uniqueness, this justifies the substitution lemma for nested mu terms even when specializing parameters creates syntactically different predicate templates. This is the necessary argument behind contextual equality substitution; one cannot simply identify independently named auxiliary function symbols. Graph translation avoids that naming issue.

## Translating checked derivations

The two descent rows are PA theorems by the least-counterexample argument in pa-predecessor-counterexample-review.md. The six arithmetic rows and three propositional rows have fixed ordinary PA proof templates. Equality substitution follows from ordinary equality substitution in the translated predicate and the term-value substitution lemma above. Literal MP and conversion preserve the normalized reading by the coherence argument.

Process the finite checked proof in order, appending these ordinary PA derivations. Translating a final literal false supplies a PA contradiction. Every operation, including generation of each concrete induction instance for a least-number proof and elimination of finite definitions, is syntactic and primitive recursive with the normalization bounds above. PA proves the translator's checker-preservation property by induction on expressions, reduction certificates and proof rows. It is not an appeal to PA's own soundness or a semantic reflection principle.

## Acceptance boundary

The reverse proof translation passes independent conventional review for the exact abstract repaired calculus. Together with the ground-assignment forward argument, this establishes the paper-level comparison between its refutability and ordinary PA refutability, internally in PA. The proof includes full induction and arbitrary nested quantifiers; it is not a quantifier-free or ground-arithmetic restriction.

Executable ordinary-proof translators remain useful implementation work but are not being represented as completed here. More importantly, no complete bounded-state binary machine has been built from this calculus. A compact axiom emitter, a local reference checker, and an internal calculus equivalence do not by themselves meet the191-state machine goal.
