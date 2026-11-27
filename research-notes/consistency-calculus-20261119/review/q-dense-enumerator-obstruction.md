# A countermodel to the dense numeric-enumerator bridge

19 November 2026. Root paper argument, independently reviewed by q_calculus
for the fixed ordinary proof predicate and the stated coding conditions. This
concerns ordinary Q proof codes, a specified exhaustive enumeration schedule,
and an explicit dense history representation. It is not an impossibility
theorem for every machine encoding ordinary Con(Q).

## Statement

Let B be I-Delta0+Omega1. Let Ref(p) be the campaign's ordinary first-order
Q-refutation predicate, with unrestricted quantified cuts retained, using its
bounded syntactic definition. Fixed polynomial-time coding functions can be
treated in their conservative bounded-arithmetic extensions.

Write Exp2(x,y) for the usual bounded graph of y=2^x. Then B does not prove

    (exists p Ref(p)) -> exists p,y (Ref(p) and Exp2(p,y)).

In particular, B does not prove that the least ordinary Q-refutation has an
exponential. The metamathematical premise used below is the known
nonprovability EFA does not prove Con(Q), with the ordinary proof-predicate
comparison made in EFA. A primary source is Buss, First-Order Proof Theory of
Arithmetic, section 4.3, printed pages 139-140, stating the Wilkie-Paris result:

https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf

## Model and cut

By that nonprovability and first-order completeness there is a model

    M |= EFA + exists p Ref(p).

Bounded least-number induction in M gives its least such number p0. This p0
is nonstandard: each actual finite putative Q-refutation is rejected, and
its finite syntactic rejection is provable in EFA. This uses the ordinary
standard consistency of Q only in the external argument that p0 is
nonstandard; it is not an extra premise in a claimed B theorem.

Put h=|p0|+2, with binary length evaluated in M. For each positive standard
integer n, let f_n=2^(h^n), which exists in M because M satisfies exp. Define
the external initial segment

    I = {x in M : x < f_n for some positive standard integer n}.

It contains p0, since p0<2^h. It is an initial substructure closed under
addition and multiplication. For example, if x,y<f_n, then both x+y and
xy are below f_(n+2). If different bounds are used, replace n by their
maximum first.

It is also closed under smash. If x,y<f_n, then |x|,|y|<=h^n, so

    x#y = 2^(|x||y|) <= 2^(h^(2n)) < f_(2n+1).

All these bounds are computed inside M. Fixed standard powers cause no
closure problem. An initial substructure closed under the language
functions inherits bounded-formula absoluteness. It therefore inherits
I-Delta0: any purported failure of a bounded induction instance would have
a bounded least counterexample in M below its given counterexample in I,
which is also in I. Closure under smash gives the usual Omega1 axiom and
the conventional conservative language extensions. Thus I |= B.

For every standard n, elementary arithmetic proves eventually

    (|p|+2)^n < p.

The nonstandard p0 exceeds the standard threshold for each fixed n.
Consequently every f_n is less than 2^p0 in M. Thus 2^p0 is not in I.
This also proves that I is a proper cut.

Ref is bounded in the common expanded language, and I is closed under
its fixed bounding functions. Hence Ref is absolute between I and M on
parameters in I. In particular, I |= Ref(p0), and p0 is still least.

The bounded graph Exp2 is absolute too. If p in I is a refutation, then
p>=p0. Its unique exponential in M is at least 2^p0, so is outside I.
Therefore

    I |= exists p Ref(p),
    I |= not exists p,y (Ref(p) and Exp2(p,y)).

This is the required countermodel to the proposed B implication.

## Consequence for the proposed deterministic scheduler

Consider the regular numeric enumerator described in q/FULL-B-TRACE-BOUNDS.md.
It tests candidate codes 1,2,..., uses a positive-duration block for each,
and accepts only an ordinary Q-refutation. Its first accepting candidate p0
occurs at a literal time N>=p0.

The dense format under discussion concatenates N+1 tape/head/control rows
and a length marker. The existence of its history code supplies 2^N,
and hence 2^p0. These implications, and extraction of the accepted proof
code, must be justified in B for the literal implementation; they are among
the explicit schedule and coding conditions of that proposed design.

If B proved ordinary Q inconsistency equivalent to existence of that
machine's dense halting history, composing its forward direction with
these coding and scheduling facts would prove the implication refuted
above. Hence that proposed numeric-enumerator/dense-history design cannot
meet the full-B requirement.

This is stronger than merely observing that B lacks unconditional exp.
It specifically refutes the QRef-conditional exponential obligation.

## A feasible recoding does not remove this obstruction

The same cut rules out a broader specified family. Suppose a machine tests
candidate codes c=1,2,... and its B-verified acceptance predicate Acc(c) has
a B-verified extractor F to ordinary Q refutations, with a fixed polynomial
binary-length bound

    Acc(c) -> Ref(F(c)),
    |F(c)| <= a (|c|+1)^d.

Fixed a,d are standard, and F is total in B, for example polynomial time.
The machine's dense accepting history is assumed to give some accepted c
and a time N>=c. Neither an ordinary-to-Acc translator nor a running-time
bound for F stronger than its stated totality is needed for this obstruction.

Inside the cut model, Acc(c) implies p0<=F(c), hence

    h <= a (|c|+1)^d + 2.

For each fixed standard m, c<=h^m would imply

    h <= a (m|h|+2)^d + 2,

which fails for nonstandard h by the elementary eventual logarithmic-growth
inequality. Thus every accepted c exceeds h^m for every standard m.

But a dense history code H in I lies below f_m=2^(h^m) for some standard m.
Its bit length is at most h^m, while its marker and concatenated rows require
at least N>=c bits. This contradicts c>h^m. Consequently I has an ordinary
Q-refutation and no such dense accepting history.

This rules out repairing the regular numeric exhaustive-search proposal by
merely choosing another feasibly decoded proof syntax. The affected family
is still specific: numeric exhaustive enumeration, a feasible refutation
extractor, and the stated dense-history bound. No claim about every small
deterministic machine follows.

## Scope and remaining options

The proof does not rule out a different deterministic machine whose
accepting time is not bounded below by its least ordinary proof's numeric
code. It does not establish a state lower bound, nor does it show that
every conventional finite-history coding has the same obligation without
examining that coding.

The circuit-tableau predicate in q/FULL-B-TRACE-BOUNDS.md does not collect
all rows into a single long integer and does not imply exp(N). The argument
therefore does not refute that proposal. It does show why its standard-model
equivalence to finite halting cannot automatically be promoted to the
B-internal dense-history comparison needed to reuse an existing frozen
halting statement. That comparison must remain explicit.

The exact ordinary proof predicate must stay fixed throughout. No
Herbrand, cut-free, valuation, or cut-restricted consistency predicate is
used in the model or substituted for Ref.

No Lean build, machine execution, or accepted new state count accompanies
this paper argument.
