# Verification scope

A smaller controller is useful here only if it starts on blank input and preserves the proof search needed for the bound. Each machine has a finite verification plus a paper argument about its unbounded computations. The [replay](replay.json) gives the checks on the exact files in this directory. Reachability in the transition graph ignores which bits are read on a particular run.

## Four changes to the implementation

* **Zermelo.** Start at old state 2, reuse the original entry state in the decoder and merge two states whose live branches are compatible. Seven old labels disappear. Both launches produce the same 186 marked cells and head, in 44,269 and 44,189 steps respectively. [The checker](Z212/check.py) covers 9,682 windows from 4,239 sites, all 72 rows of the closed register routines, and three negative tests covering startup, a scan and a diverted halt.
* **Reinhardt.** Reassociate the two instruction streams to share more subexpressions. This changes 6,052 addresses and reduces the maximum decoder depth from 40 to 30. [The certificate](Reinhardt285/verify.py) regenerates the original register program and the new encodings, checks 6,228 sites and compares physical exits, including both decrement branches. Both blank runs agree at the 7,263-step and 71,879-step checkpoints.
* **Berkeley.** Redirect the zero arms at 438 and 441 to reuse the operation sequence at 68. State 445 drops out. [Two checks](Berkeley450/AUDIT.md) agree on 37,819 leaves and 48,596 successor cases. The primary runtime count of 62 includes the return to dispatch state 7. The independent count of 61 stops before entering 7. The 242 changed leaf addresses lie between 6,654 and 6,895 inclusive. Both machines reach the same ready frame at step 755,805.
* **NF + CS.** The revised decoder omits state 138. The [predecessor replay](CS180/verify.py) checks 4,325 phases with source locations. The [separate comparison](CS180/product.py) tracks pairs of machine entries, with no source locations, and checks all 4,128 reachable pairs. It permits both outcomes for every decrement. The two blank launches agree through the 11,137-step checkpoint.

The corresponding row proofs translate between the implementations using finite decoder checks and the register invariants. For the numerical conclusion a supplied halting history gives an ordinary refutation with an elementary size bound, and the object theory has a fixed proof that nonhalting implies its consistency. This second implication is internal to the object theory. The argument requires no EFA proof of the totality of unbounded proof search.

## Two changes to the calculus

**NF + AxCount.** The previous readback rule is replaced by $Fa=b\to(Fb)T=b$ with $F=TT$. For the raw term $x$, insert the syntactic term $b=Fx$. The antecedent now asks for $b=b$. Two detachments from the unchanged axioms prove that equality. A third recovers the original unconditional readback. This use of a raw term before forming equivalence classes is essential. [The paper argument](AxCount169/LOGIC.md) also proves the new rule in the intended chart and discusses the parameter census.

The [lexical check](AxCount169/source_binding.py) and [symbolic check](AxCount169/logic_check.py) bind the rule and the three detachments to the actual program. The [physical replay](AxCount169/audit169.py) checks the 64,169-step startup and 3,298 phases, including two comparator entries. The controller has 169 states after dropping state 120. This is a full Counting construction, separate from the earlier experiment deleting extensionality.

**ZFC + I₃.** The [source checker](I3-275/program.py) reconstructs all ten templates. It allows identical continuations to share an address and requires the operation and all ordered exits to agree. The old and new programs have 8,652 and 8,684 instructions before sharing, with 8,435 and 8,467 nonjump addresses respectively. Both have 217 duplicate occurrences. A bijection of addresses with source instructions would fail even on the original machine.

The [independent checker](I3-275/independent.py) starts with the two tables and encodes each tape as two integers. It discovers the header addresses by following both branches from the entry. In descending lexicographic order of padded addresses, the only changed instruction interval begins at index 5,260. The old 474 instructions are replaced by 516. All 10,656 others agree after shifting targets. The extra converse contributes 42 sites, of which 10 are jumps. Reusing the prefix at 241 eliminates state 254. Both blank runs reach the same root in 106,890 steps. Run `python -B independent.py i3-276.tm machine.tm` from the I3-275 directory for this check alone.

### The Lean check for I₃

[Bridge.lean](I3-275/algebra/Bridge.lean) checks the equation replacement. It uses the unmodified [Meredith basis](I3-275/algebra/Meredith.lean) from [the predecessor source](https://github.com/jamesyc/BusyBeaver/blob/5a58ed23d817e2ba28cb8ed06647ce66de36041e/Turing/Calculus/RelationEquations/Meredith.lean). The first theorem, I3Audit.Algebra.preservation, proves the equivalence of the two preservation factors under the common algebraic laws. The second, I3Audit.Algebra.packed_iff, recovers those laws from the shared rows and proves the equivalence of the whole bundled equation. It assumes that the three ordinary dictionary slots together cover the triples. It places no independence requirement on the fourth slot. The old and new equations use the same fourth slot in each word.

In the I3-275/algebra directory run

```sh
python -B check.py --source Meredith.lean --lean lean
```

The [driver](I3-275/algebra/check.py) checks the original Git blob hash and compiles only the two files in a temporary directory. It treats warnings as errors and runs an axiom probe. Both declarations returned “does not depend on any axioms” under Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc. The predecessor project targets 4.36.0. This was a standalone check with the installed compiler. It did not rebuild that project. The algebraic hypotheses are explicit theorem arguments. Instantiating them in the term quotient, relating the typed dictionary to the machine, and the final metamathematical deduction remain paper steps.

## Inputs and limits

The [input instructions](INPUTS.md) identify the exact predecessor files used in the replay. The two NF verification ZIPs come from the [December 2 package](https://github.com/wlad-svennik/notes/tree/72a78fe3fe0379f2fffd369b1da5b712d1013374/nf-machines-159-170-181). The [Zermelo sources](https://github.com/elliotglazer/busy-beaver/tree/8263b906f9d1e445e74d833da4bb0e21b48c8865/research-notes/sat-z-update-20261128) include their predecessor directories. The [Reinhardt sources](https://github.com/maxilism/busy-beaver-research/tree/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/reinhardt-287-336-milestones) are credited to maxilism under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [construction note](Reinhardt285/PROOF.md) identifies the changes. The Berkeley and I₃ directories include James Chang's original tables and license notices.

Each row retains the interpretation and proof-theoretic dependencies cited in its proof. A supplied halt contradicts consistency. An alleged proof of a Busy Beaver numeral would combine with the verified finite prefix to give a proof of nonhalting and hence of the theory's own consistency. The fixed proof transformation from formalized second incompleteness then gives a contradiction. This rules out every numeral proof under the stated assumptions. It does not establish minimality or, from bare consistency alone, the absence of a proof asserting a halt.
