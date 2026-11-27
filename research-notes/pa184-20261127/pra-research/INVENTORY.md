# PA184 ordinary proof predicates over PRA

These November 27 research supplements extend the [2.0 PA candidate](../protocol-a-2.0-candidate/pa184-v2.tex), SHA-256 `566137f9c6535146244c8853d4fea15a98493af7c26cfc8690c6f1dc7327811b`. They propose that PRA proves the equivalence of ordinary PA consistency and blank-tape nonhalting of the same 184-state machine. The canonical machine SHA-256 is `8dde96bc9027696f2cbad65bdc39ac8212951c1e22ea555603c8afbd8067b197`.

The proposed base theory is first-order PRA with all primitive-recursive function symbols, defining equations and quantifier-free induction. These are linked research manuscripts. Independent review of the current numerical graph and proof-compiler arguments, complete-protocol manuscript integration, PDF QA and a distinct approved tagged commit remain outstanding.

## Applications

| ID | Exact input | Project argument |
|---|---|---|
| W02 | Positive and dual formulas for Foundation bitDef, expDef, ppow2Def and the packed exponential test with X,Y ≤ y⁴. | [Graph proof, §2](foundation-graph-pra.tex) uses the binary prefixes a_j, block positions 2^(2^j), and extracted Y digit 2^a_j. The finite masks satisfy all the literal inequalities; induction is on bounded prefix products. |
| W03 | HFS sequence domain, length, new entry, cseqDef/resultDef, succDef/limSeqDef, unbounded fixpointDef and explicitly bounded fixpointDefΔ₁. | Graph proof §§3–4 constructs the original HFS numerical history, compares any supplied witness and proves the stage bound. A positive changed-parameter computation may need a stage larger than its packed parent record, so the proof computes fresh postorder stage bounds. |
| W04 | Exact term and formula tags, VecRec, TermRec, UformulaRec1, their loaded child vectors and fresh under-binder parameters; source AX union and ten-tag dual blueprints. | Graph proof §§5–6 reduces sigma and pi syntax tests to the same PR operations and uses the d+1 cutoff for strict-child proof recognition. It identifies O with ∃d FOK(d) in PRA. |
| W05 | Ordinary Foundation to T to native. Arbitrary nonstandard-sized source, arbitrary finite vectors with default and exact induction witnesses m,b,k; native ordered guards including label zero. | [Proof maps, §§1–3](proof-maps-pra.tex) uses actual per-path environments, finite proof segments with checked conclusions, fresh label pools and rule-by-rule Boolean postorder products. Explicit predicate-hole substitutions carry their domain-invariance assumptions. |
| W06 | Native line proof to a Foundation proof with literal singleton qqFalsum; protected NNF rewriting, exact closed arithmetic induction supplier, collisions of labels and collapsed codes. | Proof maps §§4–5 checks exact Foundation sequent constructions and reinstantiates each native gate case; closes de Bruijn slots with m least/determined by actual free support and proves the reopening equations on the supplied syntax. |
| W07 | Operational witness maps of 2.0 Appendix C and W02–W06. | Composition yields the proposed PRA ordinary-Con(PA) comparison. The result has no assumed reflection or consistency hypothesis. Full review of the linked argument is still pending. |

## Numerical controls

From this directory use Node 18 or later:

```sh
node check-packed-exponent.cjs
node check-induction-closures.cjs
```

The first script compares the literal bounded double-power marker on inputs 0–256, exhausts all allowed X,Y for output y = 0–7, checks constructed positive witnesses at exponents 1–128, and exhibits 32 strict-child cutoff cases. The wrong odd-step coefficient and a corrupt packed Y digit are rejected. Taking the stage one step too early loses the new entry. The second script checks six term/formula fixtures using the square-paired integer encodings, including m=0, nested binders and unused intermediate parameter positions. It reopens the closed induction matrix to the original numerical h. Omitting the ambient depth in closure or omitting the protective lift during successor substitution causes the expected equality to fail. The largest actual quantified formula code occupies 35,960,546 bits. The tests check finite instances. The graph and map manuscripts provide the all-input arguments.

| Artifact | SHA-256 |
|---|---|
| foundation-graph-pra.tex | 55da316c312c045a03d5fd05196696083c36bc4f2d6189a91c22655ed407e9b0 |
| proof-maps-pra.tex | 4b52b19b9d5aaa80f814a2e985ef7317674a10cdf34714ed6ad8fc67e9558f47 |
| check-packed-exponent.cjs | 99cf4a753177b976835432c5d4018670a62dbf3da66e042b62a912ba94836b07 |
| graph-check.ndjson | 5ed9ecc802e8275b8780996a813bcf7966f40df6836e40d80503a98105b7ec84 |
| check-induction-closures.cjs | 54649b6997e462666c08afc413ab8c349da7b6d88bedc5558e9274e6aaa587c8 |
| closure-check.ndjson | 75d77cd5f4ad07334089ef4529d769d9ebf6fa307e35477ce9ab0a300d2599ed |

## New source-definition inspection

The following ordinary implementation files fix the formula audited here. Git blob identities were checked against BusyBeaver at the exact revision. Their software theorems are not substituted for any published external mathematical input. The earlier [2.0 application record](../protocol-a-2.0-candidate/INVENTORY.md) covers the machine, original 26-axiom presentation, finite-order interpretation and native compiler. [Pinned vendor source](https://github.com/jamesyc/BusyBeaver/tree/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/PA196/vendor/Foundation/Foundation/FirstOrder).

| Relative FirstOrder source | Git blob |
|---|---|
| Arithmetic/Exponential/Pow2.lean | `398d45ad95828e258c4651be1c0a226a6321d65c` |
| Arithmetic/Exponential/PPow2.lean | `4fc07f6e914af978654b1a6e40c104f24369fc26` |
| Arithmetic/Exponential/Exp.lean | `82ef8cc104d2c007332bde40cd233e68d8110aa6` |
| Arithmetic/Exponential/Bit.lean | `e7fae83ba20edf199c9fc20dd07a47b98a1af976` |
| Arithmetic/IOpen/Basic.lean | `84b13d1ba5c0ab04cac06ca230b6c29049579f23` |
| Arithmetic/HFS/Basic.lean | `2c8c5efe730010f7768cc66c5bea70618afc5ad4` |
| Arithmetic/HFS/Seq.lean | `519d6cdfa24e7fc2a453964e305e6417f8e833d6` |
| Arithmetic/HFS/PRF.lean | `6a1cebfc845adc1b049e44640090d120526444d9` |
| Arithmetic/HFS/Fixpoint.lean | `f12361c01cb9da9864a3e86e7ddb61ac4fa1d11a` |
| Arithmetic/HFS/Vec.lean | `c62a50bea5483f8ee7df9656ddfb751dc8ffb553` |
| Arithmetic/Bootstrapping/Syntax/Language.lean | `96d2b1df6ba3b358f19881523c8f27244628278c` |
| Arithmetic/Bootstrapping/Syntax/Term/Basic.lean | `ba22de3aad2bb88513182602202b8fb4ca72a508` |
| Arithmetic/Bootstrapping/Syntax/Term/Functions.lean | `18d59a6ed36814d856e53c2590f44ec814d7388c` |
| Arithmetic/Bootstrapping/Syntax/Formula/Basic.lean | `d8f920215a4dc7f198f506a90ca4447aa32d4e39` |
| Arithmetic/Bootstrapping/Syntax/Formula/Functions.lean | `841c1296cc804ba15a6b5244854cdc79d8b8f229` |
| Arithmetic/Bootstrapping/Syntax/Formula/Coding.lean | `35e4cc7a71c891da60f93e10485c5893f489cbf1` |
| Arithmetic/Bootstrapping/Syntax/Theory.lean | `d727f13860dd9f0d5aeca1c2dfbc5b8da21bc04d` |
| Arithmetic/Bootstrapping/Syntax/Proof/Basic.lean | `570b5269d8cf53703193737bf4d23347605e38e7` |
| Incompleteness/Definability.lean | `c7ba4ea5fbc651515c8164a4f0886642b72cbcd2` |
| Incompleteness/StandardProvability.lean | `f7da7ef3f87073234f5d7d45c1a6086a96de1ba2` |

## Findings

| ID | Issue | Resolution in this research version |
|---|---|---|
| F33 | The PA argument for HFS bit membership did not by itself prove the source's unusual bounded exponential formula in PRA. | W02 gives the packed X,Y and proves both directions, including the bound on their last block. |
| F34 | Proof verification and recursive functions use different source fixpoint formulas. A blanket d+1 stage argument fails for changed parameters in the latter. | W03–W04 distinguish fixed-stage proof/syntax recognition from existential-stage computation; the latter has explicit per-child stage certificates. |
| F35 | Merely naming PR translations leaves quantified correctness inductions over all environments or all proof codes. | W05–W06 use bounded products over the actual path, syntax-position and output records. The additional target induction instances are syntactic inputs checked by m,b,k. |
| F36 | A malformed closing substitution could pass same-name or closed-only samples. | The six exact numerical induction fixtures include nonzero bound depth, parameter gaps and simultaneous free/bound occurrences. Both independently changed traversals are detected. |
