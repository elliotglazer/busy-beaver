# Independent PA184 paper review — November 27, 2026

This review concerns the exact 184-state, two-symbol, blank-tape machine with SHA-256 8dde96bc9027696f2cbad65bdc39ac8212951c1e22ea555603c8afbd8067b197, start state 0 and halt state 184. The machine has 368 specified transitions. It does not concern an input-taking or compressed-trace variant.

The reviewed 2.0 source has SHA-256 566137f9c6535146244c8853d4fea15a98493af7c26cfc8690c6f1dc7327811b. The exact ordinary-formula bridge is foundation-graph-pra.tex, SHA-256 55da316c312c045a03d5fd05196696083c36bc4f2d6189a91c22655ed407e9b0. The ordinary proof-map verification is proof-maps-pra.tex, SHA-256 4b52b19b9d5aaa80f814a2e985ef7317674a10cdf34714ed6ad8fc67e9558f47. Those two supplements were read in full.

## Finding and scope

The original v1 release was conditional. Reading v2 and both supplements supplies project proofs for the two former obligations: all-value register command contracts and ordinary-refutation/native-refutation equivalence. The author's F37 correctly identifies an additional precision obligation: connect the structural checker to the *literal* arithmetized ordinary provability formula. The graph supplement addresses it, including the source's unusual bounded exponential predicate. It must be retained in the complete release manuscript.

No mathematical discrepancy was found in the reviewed arguments. The proposed strengthened endpoint is PRA proves nonhalting(M) iff ordinary Con(PA). PRA here is first-order arithmetic with symbols and defining equations for all primitive-recursive functions, with quantifier-free induction. This is a paper proof assessment. It is not a Lean-verified theorem claim, and it does not prove Con(PA).

Final assembled release text, PDF inspection, final input/output bindings and release status remain separate checks. This note alone does not promote a candidate to a tagged release.

## Checks of the mathematical argument

- Physical simulation: previous independent reconstruction checked 6,776 window contracts, 3,810 contracted edges, all 368 transitions, 44,181 blank startup steps, initial frame, unique halt row and graph reachability. These finite computations are used with the manuscript's arbitrary-frame and progress invariants.
- Register implementation: read the general transfer/pair/unpair/equality loop invariants, AX symbolic stack, cleanup and guard cases. Independently replayed the source checker on all 3,812 instructions and its 264 macro operations. Both changed-equality-branch and changed-symbolic-copy controls were rejected.
- Native logic: examined the two membership rewrites, code-zero handling, freshness and realization comparison, neighborhood identity, separation and adjunction. Independently replayed the 57-schema certificate; the K, Peirce and S endpoints and two negative controls passed.
- Arithmetic interpretation: reviewed finite-order records, actual-isomorphism quotient, graph recursion, full parameter induction via separation, cancellation and all 17 finite arithmetic plus nine equality axioms. No extensionality or foundation axiom is silently added to the intermediate theory.
- Forward ordinary translation: all ten Foundation proof tags use the actual free-name environment, including its default, explicit domain guards, shifted contexts and protected de Bruijn substitution. Induction recognition retains the supplied m,b,k, including vacuous slots. The translation is on coded witnesses, not a standard-model semantic argument.
- Reverse emitter: examined the NNF propositional derivation, two-cut MP, all/exs rule contexts, free-zero eigenname allocation, literal induction closure and reopening, and final singleton-falsum cut. Parameter gaps, m=0, bound-index lift and the attained maximum are accounted for.
- PRA verification: a primitive-recursive map alone is insufficient. The supplements use bounded Boolean products over the actual precomputed path/position/segment records, retain formula-congruence premises and distinguish object-theory induction instances from metatheoretic induction. The fixed-mode majorants and tree bounds are primitive recursive. Operational witnesses are actual literal tape histories.
- Exact graph bridge: checked bounded pow2/ppow2/exponential and bit definitions, including the X,Y <= y^4 bound and argument reversal; HFS domain/mapping/sequence and PRF clauses; fixed d+1 recognition versus existential-stage computations; actual positive and dual syntax/proof clauses; changed qVec parameters; malformed-input default zero; finite axiom union and StandardProvability endpoint.
- Source-specific details were compared at jamesyc/BusyBeaver commit 88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc. The accompanying JSON lists exact source blobs and text hashes. Upstream mathematical theorem names are not accepted as substitutes for the project proofs.

## Reproduction already completed

Node v24.22.3 independently replayed check-implication.cjs and check-register.cjs. Their exact output and exit status are saved here. Earlier machine reconstruction and negative controls remain in the published archive. Numerical PRA controls are recorded separately when their runs finish.

The v2 PDF compiled to 33 pages but had long path overflows. The first v3 build exposed a math-mode use of the new breakable file macro; that is a typesetting issue to correct before visual QA. Neither issue changes the transition table.
