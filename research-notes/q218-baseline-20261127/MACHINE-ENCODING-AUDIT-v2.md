# Audit of the machine encoding over B

27 November 2026. Additive audit, version 2. This supersedes only the citation and source-binding details of MACHINE-ENCODING-AUDIT.md (SHA256 a8dda85c703fb530c4728aac126a831e456bef7736d7e3b3b8801ecd259c2d82). That version named subsection 1.2.3 where the correct subsection is 1.2.8. The printed page references were correct.

Additive audit. B is I-Delta0+Omega1. This note challenges the representation assumptions without changing the pinned ordinary Q consistency predicate or silently replacing the existing machine goal.

## What the current argument actually assumes

The current predicate FH_M(D,t) requires a finite encoded computation containing a record of each physical transition of one fixed deterministic binary machine. Its bounded verifier checks the blank start, adjacent transitions and the first halting endpoint. The delimiter/length conventions imply t <= C(|D|+1) for a fixed C.

Under this convention, Parikh bounding of

    B |- Ref_Q(p) -> exists D,t FH_M(D,t)

really does imply an accepting-time bound polynomial in the BIT LENGTH |p|. No universal assertion that all computations exist is used. A supplied p funds the polynomial-size witness in this conditional theorem.

Storing only an explicit event log rather than whole tape rectangles can reduce the output from roughly quadratic to near-linear in t. Both still have at least one explicit record per step. This changes a polynomial exponent, not the polynomial-time conclusion. The independent reviewer is checking this particular conversion separately.

The existing concrete source is consistency-calculus-20261119/q/FULL-B-TRACE-BOUNDS.md, SHA256 dca9082458af2c8ede9cb41ce76d1d28753cca5afdafc5bce18687f3746e400f. Section 3 fixes row width w, total length L=(N+1)w, and the marker bound 2^L <= H < 2^(L+1). I reread that source during this audit. Its sections 2-4 already give the circuit-prefix distinction and a conditional regular-enumerator theorem; those observations are not new results of this audit. The required literal fixed-schedule machine and a B comparison back to dense halting remain separate there.

## This is a standard convention, but not the only formula called beta

Buss's Handbook chapter, section 1.2.8(m), encodes sequences as base-4 strings with binary digits and delimiters. Section 1.2.8(o) calls its entry selector the Goedel beta function. That representation has a delimiter per entry. Section 1.2.7 describes a bounded predicate asserting that a number codes a machine computation; section 1.3.4 gives the usual bounded-arithmetic treatment of polynomial-time computations.

Thus the pinned explicit-sequence convention is not an invented demand unrelated to bounded arithmetic.

Primary source:
https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf
Relevant printed pages 92-94, 87, and 103-104.

However, the classical REMAINDER version

    beta_rem(a,b,i) = remainder of a modulo 1+(i+1)b

is different. For example beta_rem(0,1,i)=0 for every i. A pair of tiny parameters, together with a binary length t, describes an arbitrarily long all-zero sequence. It is therefore false that every object called a beta code has bit length at least its decoded number of entries.

I initially suggested generic beta-to-literal equivalence during this audit. That was too broad. It requires a capacity condition or a separate theorem about the accepted computations, not merely the name "sequence code."

## A concrete prefix distinction

Take a trivial blank-tape loop whose relative two-stack configuration remains constant: repeatedly move right over an entirely blank tape, dropping irrelevant leading blank cells in the stack representation. A constant configuration sequence is a correct description of every finite prefix. A remainder-beta representation of that constant sequence can be verified uniformly without constructing a delimiter string of length t.

By contrast, the assertion

    for every t there exists an explicit t-step prefix

implies total exponentiation over B, for any prefix representation whose length is at least t. Indeed, the prefix supplies a number with at least t bits; bounded extraction then supplies the power of two of the requested length. Conversely, with exponentiation available, a fixed totalized machine can be simulated for t steps and its complete polynomial-in-t-size tableau packed by bounded induction. A halting machine is totalized here by an absorbing halt configuration.

For the trivial loop this gives a direct difference between a uniformly described run and the uniform existence of all its packed prefixes. B can verify the former; it does not prove unrestricted exponentiation and hence cannot prove the latter.

This is a PREFIX example. It does not by itself prove that remainder-beta HALTING differs from explicit-history halting for a particular fixed machine. A unique last halt and restrictions on the alphabet may force large beta parameters. A possible arithmetic-progression/lcm bound for finite-alphabet beta tableaux is being investigated by the other lane; it is not assumed in this note. Whole-configuration beta codes also need their own analysis.

## Locally quantified tableaux and finite functions

There are several distinct proposals:

* A finite function whose complete graph is encoded as a list or bit table is an explicit witness. Renaming its representation does not remove the length cost.
* A Boolean circuit or bounded formula giving a cell at coordinates (time,position) is an implicit description. Universal checks of the start, transition and endpoint conditions may be bounded formulas in its code and the numerical dimensions. These checks can describe a genuine computation in the standard model without supplying the long bit table as an object of B.
* Statements saying that each individual row or cell exists are not automatically a jointly encoded run. The required compatibility and collection principle must be proved.
* A universally quantified implication about all encoded t-step runs can be vacuously true when no such run code exists. It must not be used as existence of an accepting computation.

If an implicit circuit's output dimensions are polynomial in the BIT LENGTH of its supplied input, B can materialize the table by its ordinary feasible sequence machinery. If the dimensions are merely polynomial in a numerical t while only log(t) bits are supplied, that argument fails. The missing conversion is precisely the long-output existence issue.

A small-space enumerator may admit a bounded arithmetical description of its phases or individual configurations. Establishing local initial/step equations for this description would be useful. It would not, without a further theorem, prove existence of the entire explicit computation object required by FH_M.

## Divide-and-conquer reachability and proof certificates

A fixed number k of reachability doublings can be expanded as an ordinary formula. When k is part of the input, a compact syntax tree or circuit describing an arbitrarily deep expansion is not automatically a fixed bounded truth predicate for that expansion. The expansion length, evaluation predicate and witness bounds must be accounted for.

Likewise, a proof of a large-step simulation lemma is not itself a physical run. To use such proofs as halting certificates over B, one must prove the chosen proof/certificate system sound for actual reachability. Checking its syntactic proof rules alone is not reflection.

None of this rules out an effective compact certificate system. It identifies the extra comparison theorem needed before that certificate can replace the current halting predicate.

## What remains valid, and what is withdrawn

Valid under the explicitly pinned convention:

1. FH_M is a bounded predicate with one record per physical step.
2. Its forward ordinary-refutation theorem implies a polynomial physical accepting-time bound by Parikh.
3. The previous dense-search exclusions apply when their stated short local-certificate hypotheses hold.
4. No proof of B |- for every t there exists a complete run was assumed.

Not justified as a blanket statement:

1. Every classical beta/finite-function encoding is B-equivalent to explicit delimiter strings.
2. An arbitrary succinct reachability certificate can be expanded into a run in B.
3. The prefix beta counterexample proves a halting separation for the target machine.
4. Failure under the pinned explicit convention proves that no reasonable arithmetical halting predicate could be calibrated over B.

The goal currently includes full literal histories, so a compact alternative cannot silently be substituted. If the intended user criterion is instead any standard-model-correct arithmetization of the same machine, that is a materially different weak-base question. The mathematical machine is unchanged, but B may distinguish its consistency statements. The next necessary step is to specify the candidate alternative and prove the strongest available comparison, rather than call it either automatically equivalent or automatically illegitimate.
