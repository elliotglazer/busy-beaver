# Ground assignments close the nested-abstraction gap

19 November 2026. Independent root review of the forward translation for the twelve-row descent calculus. This supplements pa-predecessor-counterexample-review.md. It concerns the existing contextual SK conversion rule; it does not introduce lambda conversion as a new proof command.

## The exact bracket lemma

Write B_z(u) for the standard three-clause SK bracket abstraction used by sk_pa_calculus.abstract. Suppose x and z are distinct symbolic variables and z does not occur in v. Then

    B_z(u[x:=v]) = B_z(u)[x:=v].

This is literal equality of SK trees. Substitution here replaces symbolic leaves only. Prove it by structural induction on u. If z is absent from u, it is still absent after substitution, and both sides are K applied to u[x:=v]. If u=z, both sides are SKK. In the remaining case u is an application containing z; both sides use S and the induction hypotheses for its two children. The leaf u=x is already covered by the first case. Occurrence of z is preserved precisely because x differs from z and v has no z. No extensionality principle is used.

The usual application lemma also has a constructive proof: B_x(u)v contracts to u[x:=v] by contextual SK reductions, with a finite certificate built by induction on u. The first clause uses K, the variable clause uses SKK, and the application clause uses S followed by the two recursively produced reductions.

## Translation invariant

Fix an assignment rho of CLOSED well-typed natural-number SK terms to the free arithmetic variables of an ordinary formula. Translating a quantifier temporarily gives its bound variable a fresh symbolic natural-number leaf and then abstracts that leaf. All other symbolic leaves introduced while descending the formula are fresh and distinct. Hence the finished translation is ground. Renaming a fresh temporary leaf consistently before abstracting it leaves the resulting SK tree literally unchanged; this follows from equivariance of the three abstraction clauses. Binder choices can therefore be aligned for this proof without adding an alpha-conversion command to the object calculus.

More generally leave one ordinary variable x assigned a fresh symbolic leaf r and call the resulting open SK formula U(r). For every closed natural term v,

    T(phi, rho[x:=v]) = U(r)[r:=v].

At a nested quantifier, its fresh abstracted leaf z is absent from v. The bracket lemma commutes substitution through that abstraction. All remaining translation operations, including constructing d of the abstracted predicate and the encoded conjunction A, are fixed applications, so substitution commutes structurally through them too. A source binder that shadows x overwrites its assignment, and the two translations agree without changing that body. These observations give the formula-induction proof, including arbitrarily nested d terms.

For an ordinary term t free for x in phi, ordinary capture-free substitution additionally gives

    T(phi[t/x],rho) = T(phi,rho[x:=T(t,rho)]).

The term T(t,rho) is closed even when t has free variables in the source language. It is this fact that distinguishes the proof from an invalid unrestricted claim about two pointwise equal SK abstractions.

## Universal instantiation and generalization

For UI set P=B_r(U(r)) and v=T(t,rho). The translated premise is A(P). The second descent row and propositional conjunction elimination derive P(v). The application lemma reduces this to U(r)[r:=v], exactly the translated conclusion by the two substitution identities. Nested quantifiers and d require no added conversion rule.

For GEN, form the same P, recursively translate the earlier ordinary proof with x assigned first zero and then successor(d(P)), and use the application lemma backwards where necessary. Both assigned terms are closed. The two results are P(0) and P(successor(d(P))), so conjunction introduction derives A(P). Source proofs are ordinary closed-theory Hilbert proofs; a contextual variant must retain the usual eigenvariable restriction.

## Induction without comparing predicate abstractions

Let P be the actual translated predicate for phi. Let R be the actual predicate produced by translating the ordinary induction-step formula, with a fresh symbolic argument. Do not replace R under d by a separately constructed, allegedly extensionally equal SK term. Instantiate A(R) at the closed term d(P). The preceding substitution identities and application certificates convert R(d(P)) into

    P(d(P)) -> P(successor(d(P))).

Use D0 and modus ponens to derive P(successor(d(P))), then pair it with P(0) to obtain A(P). This proves the required translated full-induction axiom with the exact existing conversion rule.

## Review conclusion and boundary

The proposed nested-bracket obstruction does not require extending the target proof language. Closed assignments and fresh symbolic binders provide the missing syntactic invariant. The argument above passes independent paper review. An implementation must actually use this invariant and emit the indicated finite conversion certificates. It must not silently use arbitrary pointwise equality beneath d.

This closes the identified mathematical forward-coherence gap. It is not a completed proof compiler, complete source search, binary machine, or state-count result. The current emitter alone has 200 DAG nodes in the existing one-node-per-state construction, so a separate size reduction or compiler improvement remains necessary for the 191-state goal.
