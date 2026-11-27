# Historical reverse-direction endpoint correction

27 November 2026. This records a material source-audit finding before any proposed repair. It corrects this reviewer's shorthand suggestion that the historical native-to-Q lane already supplied the needed reverse comparison over B. It does not allege that the historical file claimed such a theorem.

The exact source is:

C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/integration/pra-proof-translation-technique-review/ordinary-q-fixed-suppliers/native-to-q-audit/native-decoder-and-rule-proof-v1.txt

Independently checked SHA256:

3542bb38a64ca1fc238664d8f9c779f3adfe4fce814186190da4e275964666b9

I read the full source, especially sections 2-5. Its target U is a fixed universal first-order theory in the signature e,R,c,b. Here e is an equality predicate, R a binary relation, c a binary function and b a constant. Its axioms are equality and congruence laws, irreflexivity of R, and complement adjunction:

    R(c(x,y),u) iff (R(x,u) implies e(u,y)).

The exact syntactic endpoint obtained from P218(p,1) is a pure LK proof of

    U => F.

U appears as fixed closed assumptions. The input decoder pays for the native aliases D(0)=Top and D(1)=F, with the R(0,0) comparison supplied by U's irreflexivity axiom. The selected endpoint is root0, which need not be the last native row.

The source explicitly states that its construction is conventional PRA reasoning, that the earlier CADJ interpretation review had weak_base_compiler=false, and that companion notes provide the consistency argument. The native-to-U derivation does not call FullTr or an ordinary-Q compiler. Its conclusion is not a constructed ordinary G-refutation of Q, and its stated PR search/proof-grafting bounds are not themselves feasible B bounds.

Therefore this file alone does not establish

    B proves NativeRef(p) implies exists q Ref_G(Q,q).

The historical PRA result remains a separate claim at its stated strength. A forward ordinary-Q compiler, a reverse B comparison, and the literal blank-machine search connection must remain separate proof obligations. In particular neither PRA consistency of U nor an external equiconsistency statement may silently replace the required B-internal comparison.

A possible repair is to translate native rows into explicit ordinary B proofs using the reviewed B-definable CADJ model, then use the pinned internal ordinary Con(Q) implies Con(B) theorem with the matching proof presentations. That is new work. It must supply its decoder, alias comparisons, syntactic row invariant, size bounds and ordinary proof-predicate transport; it is not a theorem extracted from the historical filename.