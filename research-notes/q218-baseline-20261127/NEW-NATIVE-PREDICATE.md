# Exact proposed flat/Four native predicate

27 November 2026. This specifies a replacement proof checker, not a physical
machine. Denote it P_flatFour; do not call it the old P218 predicate.

Use the repaired raw prefix pair P and I(a,b)=4P(a,b), R=4P+1,
E=4P+3, Q(x,A)=4P(A,x)+2, with the same F=1, N, Ex and And abbreviations.
Retain the four-field header and12-field row layout from the source
packed-native-proof-delta0.txt. AX, MP and GEN have the same row tags and
unused-field restrictions. MP has earlier major/minor indices and checks
major=I(minor,result); GEN has an earlier premise and result=Q(label,premise).
There are no CALL, HYP, substitution or alpha-conversion primitive rows.

AX heads1 through7 retain the exact old H1-H6 and SYM equations, with the
replacement constructors. Head8 is the Q218 TEM gate, not the Q219 gate:

 z=E(a,b), t=R(a,b), X=R(z,t), Y=R(a,t), Z=E(t,b),
 C=Ex(z,Q(t,And(I(I(Y,Z),X),I(X,I(Y,Z))))),
 Ev=I(E(a,b),Q(c,E(a,b))), Mv=I(R(a,b),Q(c,R(a,b))).

Head8 requires u=0, c!=a,b and has conclusion N(I(C,I(Ev,I(Mv,1)))).
Head9 remains R8 with u<=a and conclusion
 I(I(I(c,u),a),I(I(a,c),I(b,c))).
New head10 requires c=u=0 and has conclusion
 I(Q(a,b),Q(a,Q(a,b))).
It is Four. The four-bit minimum field width already admits head number10.

The pairing is now a bounded Delta0 graph rather than the old Cantor arithmetic
term. Its polynomial numerical bound lets each fixed-depth head expression be
expanded using finitely many bounded intermediate variables. Thus no unbounded
existential witness is introduced by the replacement. The header/digit/row
access and positive-last-row argument establishing witnesses <=(X+1)^13 are
unchanged: they concern proof-list framing, not the old constructor polynomial.

A polynomial-bit proof bank can be packed from a top binary-power witness as
in the original bounded packing proof. A fixed iteration of Omega1 pays a
fixed polynomial bit capacity once an explicit bounded construction and its
invariant have been supplied. This statement is about a given bounded proof
producer. It does not prove a deterministic blank proof search complete within
polynomial time in ordinary refutation length.

The local L99 templates replay over this constructor interface and these first
nine heads. They do not use Four as an implicit old axiom. Four is explicitly
new head10 and is an ordinary first-order valid schema, since a is not free in
Q(a,b). The complete ordinary-Q consistency equivalence for P_flatFour still
requires the finite supplier rebinding, the bounded compiler scheduler and the
reverse ordinary-proof bridge. No weaker ordinary-consistency predicate has
been substituted, and no claim of the target218 physical states is made.
