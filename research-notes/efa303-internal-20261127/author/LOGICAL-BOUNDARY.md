# Exact EFA303: the remaining logical boundary

Date: 2026-11-27. Author: EFA lane. This is a diagnosis of the precise remaining proof obligation, not a proof of impossibility. The exact machine and all published packets remain unchanged.

## 1. Three different statements

Fix the frozen ordinary binary-power theory EFA1: first-order classical Hilbert derivations, the nine arithmetic axiom families and induction for every bounded formula, including parameters. Intermediate formulas, logical cuts, and quantifier-rule uses are unrestricted. Fix the exact current numerical calculus C, including its nineteen schemas, zero, dummy2, bridge7324, MP and target1. Fix the literal binary table of 303 working states (SHA256 9f41472f17b4954da3750a1e027c2143e9a93ccb01280dd8d6974ff7b27f8571).

The following must be kept separate.

1. The accepted external conventional result identifies finite C-refutations, finite ordinary EFA1-refutations and literal halting. Its ordinary-to-C direction constructs a Boolean quotient and an ultrafilter model under Con(C), then uses soundness for unrestricted first-order proofs. The exact supplier is inputs/calculus-efa1-refutation-equivalence-source-proof.txt, SHA256 12abd60e303c93ca7f50b9859afced9715f58deedc684f7fac78e199adb59001.
2. RESOURCE-BOUND.md supplies a new author-level elementary analysis of C-refutations versus full written histories of this exact table. Its source-dependent proof pays for every earlier candidate and the complete persistent store. It is submitted for independent review.
3. The desired result is an EFA1 proof of the equivalence between ordinary Con(EFA1) and absence of those full histories. Item 1 alone is not item 3. Item 2 reduces item 3 to internal comparison of the two proof predicates.

In symbols, let E(p), C(q) and H(h) be the bounded predicates checking the three respective finite objects. Ordinary consistency here is exactly not exists p E(p), not a restriction on cut rank, proof height, or axioms. The new resource analysis proposes EFA1 proofs of

    C(q) -> exists h H(h),       H(h) -> exists q C(q).

The missing ordinary comparison is

    E(p) -> exists q C(q),       C(q) -> exists p E(p),

proved in EFA1. Negating the existential equivalences would give the requested target. No standalone consistency assumption is permissible in these internal implications.

## 2. An elementary ordinary-to-C bound is necessary, not optional

The precise hard lemma can be stated as follows:

    There is one fixed elementary term b(p), and EFA1 proves
    forall p (E(p) -> exists q < b(p) C(q)).                 [OC]

Equivalently, one may supply an elementary proof printer f and an EFA1 proof of E(p) -> C(f(p)). The output must be an actual ordinary finite C-derivation, not a circuit denoting one, an assertion that one exists, or a proof in C augmented by an unverified reflection rule.

This is not asking for a needlessly strong certificate. Suppose the unbounded implication E(p) -> exists q C(q) were already provable in EFA1. Rewrite it as

    forall p exists q (not E(p) or C(q)).

The matrix is bounded because the two concrete proof verifiers are elementary and have bounded definitions in the binary-power language. Parikh boundedness for elementary arithmetic gives a single term b(p) with the same statement and q < b(p). Bounded minimization then supplies an elementary printer, with arbitrary output on invalid inputs. The proof of correctness remains part of the requirement. A bound that is elementary for each externally fixed cut rank, but whose tower height varies with the input rank, is not one such b.

The ordinary binary-power formulation and the exact bounded-induction convention used in the Parikh theorem are the ones displayed in Avigad's paper, section 2, Theorem 2.2. This application is an inference from that theorem to the two concrete bounded proof predicates here. It does not assert that the missing b exists. [Jeremy Avigad, Number theory and elementary arithmetic](https://www.andrew.cmu.edu/user/avigad/Papers/elementary.pdf).

Under the new C/full-history comparison, an EFA1 proof of ordinary inconsistency -> full-history existence would itself imply [OC]. Consequently switching certificate formats cannot evade [OC] while retaining an EFA1-provable comparison with conventional full histories.

## 3. Where the present external argument leaves that bound

The accepted source has an exact useful bounded-truth compiler. A bounded arithmetic formula has a numerical elementary-function description, and the parameter quotient interprets its Boolean value at every tuple. The uniform downstep certificate validates each bounded induction instance in the same quotient model. This handles the nonlogical EFA1 axioms.

It does not assign an elementary-function truth value to an arbitrary unbounded formula occurring in an ordinary proof. The source is explicit: no unbounded universal is Booleanized. Such formulas are handled by ordinary first-order semantics in the completed quotient structure. Passing from that model argument to a finite syntactic refutation is the still-unquantified step.

A direct translation of all bounded induction bodies therefore does not yet consume arbitrary modus ponens whose antecedent has unbounded quantifiers, arbitrary generalization, or cut elimination on such formulas. A separate cut-preserving interpretation or a controlled finite algebraic replacement is required. No assumption that the supplied refutation has bounded rank has been made.

General first-order cut elimination can introduce an input-dependent tower. The formalized general theorem is available over a stronger arithmetic with iterated exponentiation; that fact gives no elementary bound for this special calculus. Conversely, a lower bound on general cut elimination does not prove [OC] impossible. We have not supplied a reduction from a known separation to [OC]. [Artemov and Beklemishev, Provability logic, section 10.1](https://sartemov.ws.gc.cuny.edu/files/2012/10/Artemov-Beklemishev.-Provability-logic.pdf).

## 4. Why two tempting shortcuts have not completed it

**Replacing raw descriptions by their values.** The C syntax permits arbitrarily nested EXP and SUM descriptions. Their finite syntax can be printed without evaluating them. A universal evaluator of variable description depth need not be elementary, however. Neither proof direction may silently evaluate that variable-depth syntax. In particular, representing a giant normal form by a short term is useful only if the exact C rules can establish the required conclusion without expanding or evaluating it. That additional admissibility theorem is not currently present.

**Producing a first-order proof that a C-proof exists.** A cut-preserving forcing or algebraic construction might give a short first-order arithmetic proof of an existential assertion about C-proofs. That is not automatically an actual C-proof of target1. Extracting the witness can reintroduce the normalization cost. Avigad explicitly distinguishes first-order ERA from its quantifier-free version, and his finitary conservation proof invokes a stronger metatheory for the required normalization and witness extraction. That source supplies a warning about the step; it does not settle this exact [OC]. [Jeremy Avigad, Saturated models of universal theories, sections 4 and 6](https://www.andrew.cmu.edu/user/avigad/Papers/herbrand.pdf).

The promising version of this route would provide a finite family of raw-equation proof templates that implements each unbounded logical rule or cut while retaining the requisite parameters, and an elementary bound for repeated template substitution. It must end in the actual nineteen-schema calculus. Merely naming a compressed cut eliminator or a Boolean algebra completion leaves the same obligation open.

## 5. The reverse ordinary comparison remains separately explicit

The old INTERNAL_TRANSPORT proposal addresses C(q) -> exists p E(p). It avoids evaluating raw functions: recursively print bounded graph definitions, monotone majorant terms and finite ordinary EFA1 proofs for every raw description occurring in q. For SUM, print the bounded radix-trace proof. Then replace the finitely many new symbols by their bounded definitions and eliminate the finite extension.

A fixed-size library of actual proof templates would give a recurrence S_(i+1) <= K(S_i+1)^K on printed syntax. That has a fixed-height elementary solution even when raw EXP/SUM nesting is variable, because the printer substitutes strings, not represented numerical values.

The old packet did not supply the complete ordinary Hilbert library: in particular the pairing/projection, bounded digit trace, uniqueness, and exact finite-definition-elimination templates. The current execution proof does not supply those templates either. A statement that K is larger than every template is a size argument conditional on that missing finite library. Therefore this direction remains a plausible explicit program rather than a certified ordinary proof printer. It must not disappear from the status table merely because the opposite direction is harder.

## 6. What was learned from the Q segmented-history construction

The released Q packet uses a completely reset canonical state A(k) for each trial. Its circuit can generate A(k) from the trial index and unroll a bounded local phase. EFA303 retains (t,w,d,h), appends spare cells and grows its tape gap.

There is a simple exact source counterexample to inheriting a store-independent reset contract: fresh candidate4 parses as MP(1), with zero continuation. From either (t,w,d,h)=(0,0,0,0) or (0,1,0,0), the MP comparison fails and it returns respectively (0,0,1,0) or (0,1,1,0). The counter becomes5. Thus candidate4 preserves a supplied difference in w. This does not prove that the unique actual blank run lacks a succinct circuit; it shows that the Q arbitrary-entry reset lemma does not apply.

The new resource proof takes the other route. It bounds the actual accumulated state and elapsed time by explicit elementary expressions in the candidate index. EFA can therefore write the entire preceding computation, without a small circuit or reset.

For any fixed table, a supplied generic segmented diagram can be flattened in EFA: total duration is at most K*S; a prefix-sum list, all indexed complete rows, and circuit evaluations fit fixed exponential bounds in the supplied numerical parameters. Conversely, an explicit full history gives row-selection circuits. Thus, under EFA, those certificate formats are comparable, but that comparison says nothing new about [OC]. No B-level full-history claim is transferred from Q.

## 7. Current status and next decisive result

- Exact 303-state table, current raw calculus, and external ordinary EFA1 equivalence: retained from the frozen conventional baseline.
- Raw-refutation -> complete literal run, including persistent store and spares: explicit elementary paper bound now supplied, awaiting independent review.
- Complete literal run -> raw refutation: elementary proof-annotation extraction supplied in the same note, awaiting independent review.
- Raw-refutation -> ordinary EFA1 refutation internally: finite-template proposal; complete ordinary template library still needed.
- Ordinary EFA1 refutation -> raw refutation internally: precise lemma [OC] remains unresolved.
- Herbrand consistency: no identification or replacement has been claimed.
- Impossibility: no theorem that [OC] fails has been proved.

An affirmative resolution must give [OC] (or an equivalent cut-preserving construction with a provable fixed-height bound) and complete the reverse template library. A negative resolution must exhibit an exact separation for this calculus/proof predicate, not just cite the general cost of cut elimination. The resource work shows that the persistent-store scheduler alone is not presently a reason to redesign the 303-state machine.
