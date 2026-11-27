# PA184 3.0 applications and computation inventory

The [complete manuscript](pa184-pra.tex) incorporates the PA argument and both new PRA arguments. The [2.0 inventory](../protocol-a-2.0-candidate/INVENTORY.md) specifies the earlier source inputs S01–S05, physical/native applications A01–A09, computations C01–C05, register applications R01–R04, and ordinary/proof applications P11–P20. The [PRA inventory](../pra-research/INVENTORY.md) specifies W02–W07, the 20 exact additional source blob IDs and two checker implementations. These are linked parts of this inventory, with their original version scopes retained.

| Application | Consumer in the 3.0 paper | Available input and verified conclusion |
|---|---|---|
| S01–S05, A01–A04, C01–C05 | §§1–2, Appendix A | Literal binary table, two-way blank tape, 3,812-source-leaf DAG and 47-cell decoder windows. Every contracted branch and startup cell matches. Unary-block and gate invariants extend the finite evidence to arbitrary register values. |
| A05–A09 | §§3–4 | Cantor formula tags, actual guard, closed zero line and numerical alias I(0,0)=0. Array/stack and proof-word maps compare a native line proof of 1 to a failing scheduler computation. |
| R01–R04 | §5 | Exact cyclic source syntax, 264 recovered register macro operations, symbolic AX stack, branch guards, positive-length source segments and unique source halt establish H_R ↔ H_W. |
| P11–P13 | §6 | The intermediate first-order theory has identity, membership, empty set, adjunction and full separation. Definable finite orders and finite graph collection yield the interpreted 17 arithmetic axioms, nine equality axioms and arbitrary parameterized induction. |
| P14–P16 | §7 | The explicit 57-schema calculation, fresh-label and equality rewrite proofs, neighborhood equivalence and pointed gate supply the actual native realization of the intermediate deductive rules. |
| P17–P19 | §§8–10 | Foundation's ten tags and original m,b,k induction code. Domain guards including the default, protected substitution and closing give the two ordinary proof transformations; the reverse ends in singleton qqFalsum. |
| P20 | Appendix B | The optional upstream verifier accepts integer 2 for native conclusion 1. The alternative conversion is included, and its elementary vector/round facts support the direct route. |
| W01 | Appendix C | Explicit witnesses and prefix tests give all operational arrows in PRA. Bounds are on each supplied run or proof, with arbitrary input parameters. |
| W02–W04 | Appendix D | Literal bounded exponential and bit definition, CSeq, fixed-stage vs positive fixpoints, syntax functions, axiom disjunction and ten proof clauses. The original O is provably equivalent in PRA to ∃d FOK(d). |
| W05–W07 | Appendix E | Actual path environments, syntax and proof records, guard checks and rule-9 witnesses. Quantifier-free induction gives FOK(d) → NOK(G_P(d)) and NOK(w) → FOK(G_O(w)), completing the ordinary equivalence in PRA. |

The mathematical sources from BusyBeaver, PA196/PA209 and the vendored Foundation are pinned construction data and definitions. No external published mathematical theorem is used to replace a proof obligation in these rows. General uses of PR representation, bounded Boolean induction, finite proof substitution, ordinary bit arithmetic, or finite-order iteration are justified in the applications above.

## Reproduction from this candidate directory

Use Node 18 or later, with an exact copy of the [upstream construction inputs](https://github.com/jamesyc/BusyBeaver/tree/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc) at the absolute directory UPSTREAM. Node v24.22.3 was used in the final author run.

```sh
node ../verify184.cjs "$UPSTREAM"
node ../protocol-a/check-negative.cjs "$UPSTREAM"
node ../interpretation-work/check-register.cjs "$UPSTREAM"
node ../interpretation-work/check-implication.cjs
node ../pra-research/check-packed-exponent.cjs
node ../pra-research/check-induction-closures.cjs
node check-assembly.cjs
```

[author-replay.ndjson](author-replay.ndjson) contains the ten output records from all seven final runs, bound to the checker names and the final manuscript. SHA-256 `4e73f556f0e087165634775c71992e573af60b865f8ca717c57f69273dc5cd9a`. The earlier pre-typography replay remains available with its earlier TeX hash.

The literal rows reconstructed from the printed appendix have the canonical hash. All 46 references resolve to 16 labels, and the wrong printed transition is rejected. The register and source checks cover every specified row, destination and fixed macro. The packed-block and closure fixtures sample their explicitly stated finite domains; Appendices D and E supply their universal proofs. The checkers assume correct execution by JavaScript/Node, exact BigInt arithmetic, exact host integer arithmetic within the small bounded layout checks, and accurate reading of the versioned inputs; these ordinary computation assumptions are recorded throughout the cited inventories.
