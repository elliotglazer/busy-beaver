# The two no-symmetry probes have different mathematical status

19 November 2026. Conventional source and mathematical review. No new machine
simulation theorem or B-internal literal-halting equivalence is claimed.

The 214-state original-point probe cannot use the proposed ordinary Q
interpretation. The 215-state reversed-point probe is not refuted by that
countermodel. In ordinary first-order logic the reversed point actually forces
the omitted symmetry axiom. Its translation into the weaker native calculus
remains an explicit obligation.

## Exact theories and source match

Use R(container,member), with primitive E separate from logical equality. Let
T0 contain the following sentences in ordinary classical first-order logic.

- IRR: for every x, not R(x,x).
- SERIAL: for every x there exists y with E(x,y).
- LEFT: E(a,b) implies R(a,d) implies R(b,d).
- RIGHT: E(a,b) implies R(d,a) implies R(d,b).

The original-point CADJ scheme is

    for all x,y, exists z, for all u,
      R(z,u) iff (not R(x,u) or E(u,y)).

The reversed-point CADJ scheme is

    for all x,y, exists z, for all u,
      R(z,u) iff (not R(x,u) or E(y,u)).

The source probe generator retains the six native logical heads, GEN, rho8,
the two guarded atomic-vacuity heads and the original search driver. Its two
formulas differ exactly in the point atom above. Its output hashes are
dab1a0c4c3dede834d1c093a9945d69c08b4b731990f54918ca66525c24fa631
and e134be8886e77c39cc0a58ed826ddcf70aa8b36deeda7f7415393f66e4ff31b3.

The retained heads are Ex_x Q_x A -> A, commuting universal quantifiers, LEFT,
RIGHT, mirrored Ex_x E(y,x), and universal distribution with exchanged
antecedents. Ordinary quantifiers validate the purely logical heads. SERIAL
validates mirrored h5 for distinct labels; coincident h5 labels require an
E-reflexive object. The countermodel below has canonical reflexive objects.
IRR validates the native false alias. Thus the model is a sound valuation for
the actual original-point source calculus, not merely an unrelated theory.

## Recovered obstruction for the original-point probe

The prior read-only audit already supplied a stronger countermodel than the
plain-adjunction countermodel mentioned in Q190-STEP1.md. Its sources are
lanes/equality-seed/full-q-n-calculus/cadj-no-symmetry-decidable-model.txt and
lanes/k-schema/viable-alternative/decidable-no-symmetry-model-review.txt in the
12 November k215-optimization archive. That finding had been omitted from
the current campaign report.

Here is the construction in compact form. Put P={U,L} x Z. A canonical point
p=(o,a) has row H(U,a)={(_,n):n>a} or H(L,a)={(_,n):n<a}. A ghost carries a
finite perturbation A=H(o,a) symmetric-difference F, plus a canonical profile
pi(g)=(o,b) whose ray contains A. Such b exists by choosing it beyond all
finitely many exceptional coordinates. Canonical objects have pi(p)=p.
All canonical points and all permitted tagged ghosts belong to the domain.
Set

    R(x,u) iff pi(u) belongs to A_x;
    E(x,y) iff y is canonical and y=pi(x).

SERIAL, LEFT and RIGHT follow from A_x contained in A_pi(x), and equality of
profiles along E. IRR holds because pi(x) lies outside its own strict ray and
therefore outside A_x. Original-point CADJ requires the row

    complement(A_x) union {y}, if y is canonical;
    complement(A_x), otherwise.

This is another finite perturbation of a strict ray. Complement reverses the
ray and toggles both orientation copies of the boundary. A new dominating
profile makes the required row an available ghost. This proves every CADJ
instance, not only finitely sampled instances.

Take g with row H(U,0) and profile p=(U,-1), and let d=(L,0). Then E(g,p) and
R(p,d) hold, whereas R(g,d) does not. Reverse-container transport fails.

More strongly, this model has decidable complete first-order theory. An
object is a fixed tuple of tags, integer coordinates and two finite integer
sets. The domain guard, R, E and equality are definable in weak monadic
second-order successor arithmetic. Signed integers use two natural-number
copies. The construction uses no finite binary-relation quantifiers or
cardinality comparisons. WS1S is decidable, as in Buchi's original paper
https://doi.org/10.1002/malq.19600060105 and the explicit implementation paper
https://www.cs.umd.edu/~gasarch/papers/wia96.pdf . Naming any finite tuple of
objects preserves decidability.

Consequently T0 plus original CADJ has no ordinary effective finite-dimensional
interpretation of Q, even with definable quotients and admissible finite
parameters. Otherwise its decidable model would induce a consistent decidable
complete extension of Q, contradicting essential undecidability. This rejects
the intended ordinary-interpretation repair for probe214. It does not rule out
every conceivable syntactic consistency reduction or prove B-nonhalting of
that particular literal table.

## Positive theorem for the reversed-point theory

Theorem: ordinary first-order T0 plus reversed CADJ proves that E is an
equivalence relation and both R coordinates respect E in both directions.
In particular it proves SYM. The proof is finite and uses no induction,
truth predicate, model existence, cut elimination or arithmetic strength.

1. Every row has a complementary row. Apply reversed CADJ to (x,x). If
   E(x,u) and R(x,u), LEFT gives R(u,u), contrary to IRR. Therefore
   E(x,u) implies not R(x,u), and the witness c satisfies
   R(c,u) iff not R(x,u), for every u.

2. E-related objects have identical R columns. Assume E(a,b). RIGHT gives
   R(x,a) -> R(x,b). Apply RIGHT to a complementary row c to get
   not R(x,a) -> not R(x,b). Contraposition supplies the converse.
   Thus R(x,a) iff R(x,b), for every x.

3. Every object belongs to some row. Fix a, and choose b with E(a,b).
   Apply reversed CADJ to (a,a), obtaining z. At b its right side is true
   because E(a,b), so R(z,b). Step2 gives R(z,a). No reflexivity of E was
   assumed here.

4. If E(a,b), their E columns are also identical. Choose a row x with
   R(x,a) by Step3. Step2 gives R(x,b). For an arbitrary y, apply reversed
   CADJ to (x,y), obtaining z. At a and b the two equations reduce to
   R(z,a) iff E(y,a) and R(z,b) iff E(y,b). Step2 applied to z equates the
   left sides. Hence E(y,a) iff E(y,b), for every y.

5. E is reflexive. Given a, SERIAL provides b with E(a,b). Apply Step4
   with y=a to infer E(a,a).

6. E is symmetric. Given E(a,b), Step4 with y=b equates E(b,a) and
   E(b,b); the latter holds by Step5. It is transitive as well: E(b,c)
   and Step4 with y=a give E(a,b) iff E(a,c).

7. LEFT and RIGHT with symmetry give both reverse transports.

By symmetry the two CADJ point orientations coincide. Therefore the ordinary
reversed-point theory and the ordinary original-point theory with SYM prove
each other's finitely many extra axioms by fixed proofs. For standard flat
proof strings with shared rows these finite proof insertions have polynomial
size and do not call for normalization of quantified cuts.

The old ray model does not extend to reversed CADJ. In that model g and its
profile p above have identical R columns, while E(p,p) is true and E(p,g)
is false. Let x=(L,0); both R(x,p) and R(x,g) hold. Reversed CADJ(x,p) would
require R(z,p) true and R(z,g) false, contradicting equality of those columns.
This is why the 214 obstruction cannot be copied onto 215.

## The remaining native-calculus obligation

Steps1-7 are an ordinary first-order proof. They freely specialize universal
CADJ matrices and primitive E atoms. The native calculus has not yet earned
general universal instantiation or full E substitution. Its reviewed
neighborhood adapter obtained those only after the reverse transports. Using
that adapter to replay this argument would be circular.

The useful next target is a native derivation of the Step2 column-equivalence
and Step4 E-column lemmas from reversed CADJ, using only the actual retained
heads, guarded vacuities and closed GEN. Alternatively, replace the source
proof calculus by a complete ordinary first-order calculus with verified
bounded proof translations. Neither has been completed here. Even a successful
native adapter would leave the independent full-universe B computation bridge
and a 25-state reduction from the measured215 table.

No target count or internal literal-halting goal is achieved by this note.
