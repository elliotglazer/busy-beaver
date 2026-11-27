# Native reversed-CADJ extraction, partial result

19 November 2026. Two exact closed native lemmas were constructed and replayed.
Neither proves the missing column equivalence, symmetry, or the B-internal
literal-halting theorem. No countermodel to the complete reversed-point native
calculus has been found.

The ordinary first-order proof in REVERSED-CADJ-ADAPTER.md remains valid. Its
Step3 has a shorter proof: a complement of row a contains a by IRR. SERIAL
is only needed later to derive E reflexivity. This simplification still uses
positive universal instantiation when moved to the native calculus.

## Reversed CADJ gives an E-related member

Let

    e = E(b,u), r = R(z,u), p = R(a,u), q = (p -> e),
    M = ((q -> r) AND (r -> q)).

The exact first root is

    Q_u M -> Ex_u (E(b,u) AND R(z,u)).

It has no freshness guards. Under M and e, propositional logic gives q and
then r. Thus M -> (e -> (e AND r)) is a closed native theorem. GEN_u and
normal distribution put that implication under Q_u. Quantified modus ponens
then uses the actual H5 witness Ex_u E(b,u). It does not assume E symmetry
or specialize any quantified E atom.

The endpoint is an existentially witnessed member. It is not R(z,b).
Forward member transport has orientation

    E(b,u) -> (R(z,b) -> R(z,u)).

Transporting the constructed member back from u to b would require precisely
the missing reverseRight theorem. This is the first concrete boundary in the
attempt to replay the ordinary argument.

## Complement disjointness can be negatively specialized

Let

    C = ((R(z,u) -> not R(a,u)) AND
         (not R(a,u) -> R(z,u))),
    D = not (R(z,v) AND R(a,v)).

The second exact root is

    Q_u (D -> Q_u D) -> (Q_u C -> D).

The explicit quantified vacuity premise is supplied by the usual guarded
atomic vacuities when u is different from a,z,v. Keeping it explicit makes
the exported fragment independent of which CADJ orientation occurs in the
gate. It is a logical premise, not an unmentioned theory-strength assumption.

Under C, E(v,u), R(z,v), and R(a,v), two instances of H4 give R(z,u) and
R(a,u), contradicting the first conjunct of C. Discharge assumptions to get
C -> (E(v,u) -> D). GEN_u and the previously replayed
nativeSpecializationQuantifiedInputs template use H5 and the supplied vacuity
to give the displayed theorem. No reverse transport is used.

This extracts the negative half of the complement equation. The positive
coverage formula R(z,v) OR R(a,v) does not follow by the same specialization
recipe. Direct transport takes positives at v to u; it does not take their
negations to u. Invoking the completed neighborhood substitution interface
here would again assume the desired reverse transport.

## Reproducible certificate and checks

build_reversed_cadj_native_partial.py reads the archived term builder and
replay definitions without running their writing mains. It writes only in
the current q directory. The certificate is
reversed-cadj-native-partial.json, SHA256
87329dadbae0a11ae94a3ab0a78b91e1378aa5a36256e16bb17214580cc723da.

Its63 dependency templates use only GEN, H1, H4, H5, H6, MP and the restricted
propositional R8. Its closure contains no SYM, GATE, substitution rule,
universal-instantiation rule or assumption node. GEN is applied only to closed
nodes. The related-member root has302 compact rows; the disjointness root
has383. The expanded proof trees are measured symbolically and are not
materialized.

The unchanged archived native replay accepts both roots. Negative controls
reject reversed H5 arguments, reversed H4 arguments, and replacement of the
existential related-member conclusion by the unproved direct R(z,b) conclusion.
The receipt is reversed-cadj-native-partial-receipt.json. These are native
proof checks, not Lean kernel proofs or machine simulations.

The next missing theorem is still native reverseRight or a substitute that
supplies the positive coverage/point specialization without it. The ordinary
proof, a successful partial certificate, and the measured215-state table do
not together establish that theorem. All count and B-computation obligations
remain in force.
