# Ordinary proof codes

Read [arithmetic](ARITHMETIC.md) and [the modal translation](MODAL.md) together. The ordinary syntax and rule definitions are provided in `logic/` for inspection. Older machine constants, executable and module references concern earlier presentations and serve only to identify the proof ingredients. [The present argument](../DIRECT.md) determines the table, shifted syntax, collision test, command stream, exposure and proof search. The supporting formal sources do not prove the 141-state theorem.

## Correction to the ordinary predicate

First define Check(p,x) to verify the whole named Hilbert proof list p, its witnesses and references and that its last formula is x. Use its fixed PA-provably correct computation graph throughout, with Pr(x) asserting existence of such a proof. Specialize to the code of falsum only for the refutation comparison. The arithmetized derivability conditions refer to this variable-conclusion predicate. They do not follow from a graph comparison restricted to falsum.

The finite template argument is a paper route to the ordinary numeral conclusion. For the precise Foundation equivalence keep the separate graph comparison and emitter imports. Neither that code comparison nor the Gödel argument has been checked end to end in Lean here.

[Selection](POSITIVE.md), [relative generalization](RELATIVE.md), [the older calculus](CALCULUS.md) and [the proof translation](TRANSFER.md) document the earlier lemmas. Those notes use earlier constructor codes. Read them only for the claims transferred in the two proof-code notes and the new direct proof. The generalization and reverse translation must allow arbitrary formula depth. The imported emitter argument and exact proof predicate require human review. [Credit and sources](SOURCES.md).
