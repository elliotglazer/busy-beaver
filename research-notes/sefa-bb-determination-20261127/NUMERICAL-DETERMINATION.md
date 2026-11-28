# Ordinary consistency and proof of a numerical Busy Beaver value

Let \(S=\mathrm{EA}+\mathrm{Tot}(\mathrm{superexp})\), called SEFA here. Its underlying language has exponentiation and bounded induction. Totality of superexponentiation means that the iteration starting at \(1\) with \(a_{i+1}=2^{a_i}\) exists at every height. The argument below already works in EA apart from a separately stated hypothesis on a particular machine. The object theory \(T\) can be arithmetic or a set theory with a specified interpretation of arithmetic. All proof predicates refer to ordinary syntactic proofs.

## The numerical assertion

Fix a positive standard \(n\). Machines have a binary initially blank tape, \(n\) working states, a separate terminal state, and a designated initial state. Time is the number of transitions before first entering the terminal state. Let \(H_e(t)\) say that the machine with finite table \(e\) first halts at step \(t\). For fixed \(n\), deciding \(H_e(t)\) by \(t\) steps of simulation is elementary. An explicit complete trace uses \(O((t+1)^2)\) bits for the tape rows, plus state and head fields. The tape outside \([-t,t]\) stays blank. One can pad a smaller fixed machine with unused states.

Write \(V_n(b)\) for the conjunction that some such machine first halts at \(b\) and every such first halt occurs by \(b\). The uniform upper-bound conjunct suffices below. If \(I\) is the arithmetic interpretation in \(T\), define

\[
D_n(T)=\exists b\,\exists p\;
 \operatorname{Proof}_T(p,\operatorname{subNum}(\ulcorner V_n^I(x)\urcorner,b)),
\qquad C_T=\neg\operatorname{Pr}_T(\ulcorner\bot\urcorner).
\]

The proof predicate outside the quotation is in the metatheory. Substitution inserts one particular numeral before proof checking. In set theory this is the sentence under the chosen interpretation of natural numbers, with its numeral representation fixed. A proof of \(\exists b\,V_n^I(b)\) does not supply a witness for \(D_n(T)\).

## A sufficient two-direction criterion

Fix a particular table \(M\) of at most \(n\) states, and put \(U_M=\forall t\,\neg H_M(t)\). Assume the following.

1. The ordinary proof notation of \(T\) has elementary axiom-witness and rule verification. Through \(I\), \(T\) interprets enough arithmetic for the ordinary derivability conditions. EA verifies the proof operations for this interpretation, including the uniform insertion of proofs of concrete bounded computations. The self-consistency formula in \(T\) is \(C_T^I\) for this very proof notation.
2. \(S\) proves \(\exists t\,H_M(t)\to\operatorname{Pr}_T(\ulcorner\bot\urcorner)\). A sufficient way to discharge this condition is a provably total, verified transformation from a full blank halting history to an ordinary refutation.
3. There exists a fixed ordinary \(T\)-proof of \(U_M^I\to C_T^I\). A paper derivation of this fixed implication in a weaker theory may be embedded in \(T\) once that embedding and the agreement of predicates are established. This hypothesis does not require \(S\) to verify a total compiler on all ordinary \(T\)-proofs.

Then \(S\vdash C_T\leftrightarrow\neg D_n(T)\).

**Proof.** From a proof of falsehood, append a fixed explosion to obtain a proof of \(V_n^I(0)\). This is an elementary operation on proof codes. It proves \(\neg D_n(T)\to C_T\).

For the other implication reason in \(S\), assume \(C_T\), and suppose \(p\) is a proof of \(V_n^I(\bar b)\). By (2) the literal machine survives through step \(b\). Generate its bounded computation, including the starting configuration and the state after the last step. Certify in \(T\) the concrete bounded assertion \(\forall s\le\bar b\,\neg H_M^I(s)\). For an elementary trace verifier, EA can construct the complete trace and its proof, or use formalized \(\Sigma_1\)-completeness on the verified bounded computation and the fixed theorem on deterministic simulation. With unary numerals the size bound is still elementary in the *value* \(b\). This operation works for every coded \(b\) in every model of \(S\).

Append to \(p\) an instantiation of its upper-bound conjunct with the fixed table. Inside \(T\) this gives \(\forall s\,(H_M^I(s)\to s\le\bar b)\). Join the two derivations to produce a proof of \(U_M^I\), then append the fixed proof in (3) to produce a proof of \(C_T^I\).

For clarity, the last application of second incompleteness is a proof-code transformation. Fix a diagonal sentence \(G\) with a \(T\)-proof of \(G\leftrightarrow\neg\Box_TG\). Here boxes in object-language formulas refer to the interpreted ordinary proof predicate. Inside \(T\), \(\Box_TG\) implies both \(\Box_T\Box_TG\) and \(\Box_T\neg\Box_TG\), hence \(\Box_T\bot\). Therefore \(T\) has a fixed proof of \(C_T^I\to G\). Given any \(T\)-proof \(q\) of \(C_T^I\), append that implication to obtain a proof \(r\) of \(G\). Append the diagonal equivalence to \(r\) to get a proof of \(\neg\Box_TG\). Certifying the actual proof code \(r\) gives a separate \(T\)-proof of \(\Box_TG\). Joining them produces a \(T\)-refutation. EA verifies these elementary proof constructors under (1). Applying them to our constructed proof of \(C_T^I\) contradicts \(C_T\). This proves the claimed biconditional. \(\square\)

There is a useful variant when no fixed proof as in (3) has been identified. In its place one can prove directly in \(S\) that \(C_T\to\neg\operatorname{Pr}_T(\ulcorner U_M^I\urcorner)\). The same bounded computation proves the result. This formulation also allows transfers via a different theory whose nonhalting proof obstruction survives the transfer of proof codes.

## What a machine-specific paper must supply

The finite step bound and proof constructors above are uniform in the symbolic numeral \(b\). This uniformity is the difference between an external assertion about all standard \(b\) and a theorem inside \(S\). A proof of the full calibration inside \(S\) suffices when \(T\) can use its interpreted version. When a stronger metatheory already proves the calibration and \(T\) contains that metatheory, the new work often reduces to (2). A proof in \(T\) of “a halt implies that a refutation exists” alone cannot replace (2). Certifying a particular halt and combining it with that object theorem gives a \(T\)-proof of the *existence* of a refutation. The needed witness in the metatheory is a refutation itself.

The proof uses ordinary consistency. It needs no assumption that every \(\Sigma_1\) theorem of \(T\) is true and no numerical evaluation of \(BB(n)\).

For elementary proof operations and formalized derivability, see L. Beklemishev, [Reflection principles and provability algebras in formal arithmetic](https://www.mathnet.ru/links/0f2b7ab215989197f0a05336e81f1ff7/rm1401_eng.pdf), and S. Artemov and L. Beklemishev, [Provability logic](https://sartemov.ws.gc.cuny.edu/files/2012/10/Artemov-Beklemishev.-Provability-logic.pdf).

