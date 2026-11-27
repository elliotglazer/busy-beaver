# Guards for the replacement raw-child syntax

27 November 2026. This records independently reviewed constructor facts and
the guard-transfer criterion. The subsequent full finite-library replay is
recorded in L99-REBIND.md; it supersedes the pending status at the end of this
original note.

For positive P(a,b), put k=|a| and l=|b|. The exact arithmetic form is

    P(a,b) = (H(k)*2^k + a)*2^l + b,
    H(k)   = 2^(2*|k+1|-1) + k+1.

The exceptional pair is P(0,0)=0. Here |a| is binary bit length, with |0|=0.

## Strict monotonicity

For fixed b, increasing a never decreases k, H(k), or 2^k, and strictly
increases the explicit a contribution. Thus P is strictly increasing in its
first argument off the exceptional pair. For fixed a, increasing b never
decreases l or 2^l and strictly increases the explicit b contribution. The
exceptional value zero lies below every nonspecial output. This proves strict
monotonicity in both raw operands, without any assumption that they are valid
formula codes. The reviewer supplied and checked this arithmetic argument.

Consequently I=4P, R=4P+1, E=4P+3, and Q(x,A)=4P(A,x)+2 are monotone in their
respective numerical arguments. I(a,b) weakly dominates both children; it is
strict off (0,0). The weak form matters because I(0,0)=0 is retained.

## Which certificate steps transfer

Structural AX, MP, GEN, and CALL identities transfer whenever the same tagged
constructors and literal raw children are used. Saved inequalities obtained
by transitivity, constructor monotonicity, or I-child dominance transfer from
the reviewed facts above. Required disequalities must still be justified by
explicit caller conditions, tag residues, injectivity, or genuinely strict
constructor paths. A weak path through I(0,0) is not a strict path.

Fixed probe labels such as 100 and 4096 are arbitrary natural labels. Their
endpoint disequalities must be retained or checked explicitly. They must not
be inferred by decomposing those numbers with the old Cantor pairing.

No Cantor-specific difference, gap, symmetry, or polynomial identity has been
proved for the replacement codec. Any saved certificate using such an
identity requires a separate argument.

## Pending source binding

The exact finite sources being inspected are the retained
native-neighborhood-probe-change-certificate.json and
native-universal-instance-certificate.json under the old archive's
lanes/k-schema/viable-alternative directory. A complete inventory and replay of
their guards is still pending. The constructor facts alone do not establish
that all those guards satisfy this transfer criterion.
