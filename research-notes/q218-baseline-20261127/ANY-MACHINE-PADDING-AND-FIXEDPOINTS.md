# Any-machine target: padding, local certificates, and self-reference

27 November 2026. Additive note. No state bound is assumed. This preserves ordinary unrestricted Ref_G(Q), B = I-Delta0+Omega1, and the literal full accepting-history predicate. It does not alter any frozen construction or claim that no calibrated machine exists.

## Current result

No unconditional deterministic blank-machine construction has been verified over B. Removing the state bound removes a compilation constraint but does not remove the search requirement. The finite Cantor model, finite T_C interpretation work, and supplied-proof translations remain useful; none supplies that search requirement by itself.

For a fixed candidate M write H_M = exists D,t FH_M(D,t), where D explicitly contains its computation. The target is B |- H_M iff exists p Ref_G(Q,p).

By the already reviewed Parikh argument, its forward direction and the ordinary comparison Con(Q) -> Con(B) imply a fixed polynomial bound on accepting TIME in the BIT LENGTH of a supplied ordinary B refutation. This is a necessary condition, not a general impossibility theorem.

## Local-certificate corollary

Here is a stronger version of the dense-enumerator exclusion that does not assume an executable certificate-to-proof printer.

Suppose Cert(c) is one fixed bounded formula in the agreed B presentation. Any auxiliary verification traces in its definition must already have fixed term bounds in c. Assume:

1. B proves Cert(c) -> exists p Ref_G(Q,p).
2. B proves FH_M(D,t) -> exists c <= (t+1)^a + a Cert(c), for a fixed standard a.
3. B proves Ref_G(Q,p) -> H_M.

Under external consistency of B, these three assumptions cannot all hold.

For (1), apply Parikh to the dummy-branch formula

    exists p [(not Cert(c) and p=0) or Ref_G(Q,p)].

The boundedness assumptions give a fixed numerical term bound and hence a polynomial BIT-LENGTH bound on p in |c|. Ordinary inclusion of a Q refutation in B gives some B refutation of polynomial bit length in |c|. Assumption (2) therefore gives a B refutation of polynomial bit length in log(t+2).

This is precisely the short reverse premise of NONCONSTRUCTIVE-CALIBRATION.md. Compose (3) with the ordinary B-to-Q consistency comparison, choose a least numerical B refutation, and use its polynomial accepting-time bound. The resulting B refutation has polylogarithmic bit length in the least refutation's bit length, contradicting minimality above a fixed threshold. External Cons(B) pays the remaining finite threshold check; ordinary Goedel II gives the contradiction.

Thus a nonconstructive local interpretation of the accepted certificate does not rescue dense enumeration. A polynomial-time printer is unnecessary for this exclusion.

The restriction to Cert(c), independently of the long D, is essential. If the reverse theorem is Cert(c,D) -> exists p Ref_Q(p), Parikh's bound may depend on |D|. A full-history input of t or more bits then gives only a polynomial-in-t refutation bound, and this argument does not exclude it. A short root naming a large dictionary similarly does not qualify unless all proof support can be absorbed into a bounded Cert(c) with the required local soundness theorem.

The independent reviewer accepted this corollary in a message on 27 November, specifically retaining the independence from D. A file-bound receipt is requested separately.

## Why superpolynomial padding does not supply the missing theorem

One proposed repair is to pad an ordinary proof until an exhaustive search has time polynomial in the padded length. That may change an external runtime comparison. To preserve the intended B equivalence, one still needs

    B |- Ref_G(Q,p) -> exists z Pad(p,z).

If Pad is bounded, Parikh yields some such z with |z| <= C(|p|+1)^d, for fixed C,d. Therefore a padding convention that forces every admissible z to have superpolynomial bit length in |p| cannot satisfy this theorem, assuming Cons(B) and the ordinary comparison.

More precisely, it suffices that for every fixed C,d, B proves, above a fixed standard threshold N(C,d),

    Pad(p,z) -> |z| > C(|p|+1)^d.

The assumed totality and Parikh then force every Q refutation below one fixed bit-length threshold. External Cons(B), hence Cons(Q), gives a finite check of those codes; B would prove Con(Q), and then Con(B), contradicting Goedel II.

An especially concrete example is padding that requires |z| >= p. The usual bit-length inequalities make the numerical p larger than any fixed polynomial in |p| once |p| is sufficiently large; no total exponentiation function need be postulated to express this comparison.

This argument concerns padding that is required for every original refutation. It does not exclude a proof transformation that finds some genuinely different, polynomial-size witness. Providing that transformation and a blank schedule remains substantive work.

## What self-reference does and does not pay

The recursion theorem can produce a fixed program whose own index appears in its test. An arithmetical diagonal lemma can produce a sentence referring to its own provability. Neither theorem alone proves in B that exhaustive enumeration reaches a supplied certificate with an existing literal full history.

For example, a program that tests successive codes for a proof about its own halting still needs the implication from a supplied successful code to existence of the completed search history. The numerical enumeration may take time exponential in the supplied code's bit length. Merely proving the successful code's local test or identifying the program's index does not construct that history.

If a self-referential program has the local-certificate interface above, the corollary applies regardless of what the certificate says. If its soundness genuinely uses a long history, it lies outside that corollary and needs a separate proof. No claim is made that every fixed-point construction has the excluded interface.

Likewise, a very large fixed interpreter, a fixed finite portfolio of enumerators, or an added fixed startup computation changes constants. It does not turn a required superpolynomial conditional history into a polynomial one. This observation does not cover a substantively different search algorithm.

## Detector versus proof printer

For an arbitrary calibrated machine, bounded simulation supplies a unary polynomial-time detector with slack: at a sufficiently large polynomial clock it says yes whenever an ordinary refutation of the supplied bit length exists; yes implies that some ordinary Q refutation exists. Parikh also bounds the latter refutation's bit length.

A full-B existential reverse theorem does not automatically provide a polynomial-time algorithm printing that proof. In particular, a B proof of "there exists a Q refutation" is not itself a B refutation. One may not feed it into the previously established B-refutation-to-Q-refutation selector.

The witnessed reverse already proved for P_flatFour has additional source structure and does provide a printer. It must not be silently generalized to every possible M. This leaves open a candidate whose short accepting computation is B-calibrated by a nonconstructive reverse theorem.

## Source dependencies

The exact ordinary predicates, full bounded-induction presentation, finite-threshold argument, and consistency comparison are those of B-PRESENTATION.md and NONCONSTRUCTIVE-CALIBRATION.md. The latter is pinned at SHA256 a8e352f93f9a6598081f3a781a9178c3a40868c2b98e9233b493d78a371a91ba.

Parikh bounding and fixed-term growth are from Buss, First-Order Proof Theory of Arithmetic, Theorem 1.2.7.1 and section 1.3.1:
https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf

No source is cited for an unconditional no-machine theorem, because no such theorem has been established here. The verified conclusion is that these familiar repairs do not yet provide the requested machine, with the local-certificate and forced-padding cases excluded under their explicit hypotheses.
