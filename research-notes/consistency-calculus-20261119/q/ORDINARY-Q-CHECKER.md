# An explicit verifier for the exact ordinary Con_G(Q) convention

19 November 2026. The executable reference is ordinary_q_checker.py. Its bounded tests are test_ordinary_q_checker.py and ordinary-q-checker-tests.json. This is an independent iterative implementation of the already selected ordinary Hilbert convention, not a new consistency notion or a literal two-symbol machine.

## 1. The exact source convention

The read-only source is lanes/logical-basis/bb195-metatheory/ordinary-q-flat-verifier.py and its correctness/alignment notes in the k215-optimization archive. The source SHA256 is 25ad17631deb177a4f53f0c2a6850d8843b66bafb217e2dbfe5d6535b7fb3284. The noninterpretability audit explicitly selected its uncapped finite-equation predicate as Con_G(Q). The new checker uses the same fields, rule numbers, binders, and G representation. It imports none of that implementation. The diagnostic test imports the old checker only for a bounded comparison.

Terms are Var(i), Zero, Succ(t), Add(t,u), Mul(t,u), where i is any natural number, including zero. Formulas are False, Eq(t,u), Imp(A,B), All(i,A). Negation is Imp(A,False). Exists(i,A) abbreviates Imp(All(i,Imp(A,False)),False). Formulas are explicit prefix trees. Repeated proof lines are referenced by index, not unfolded into proof trees.

Term fields are:

| Constructor | Prefix fields |
| --- | --- |
| Var(i) | 0,i |
| Zero | 1 |
| Succ(t) | 2, followed by t |
| Add(t,u) | 3, followed by t,u |
| Mul(t,u) | 4, followed by t,u |

Formula fields are:

| Constructor | Prefix fields |
| --- | --- |
| False | 0 |
| Eq(t,u) | 1, followed by terms t,u |
| Imp(A,B) | 2, followed by formulas A,B |
| All(i,A) | 3,i, followed by A |

The parser always knows whether it expects a term or a formula. Unknown tags, missing children, and unused fields invalidate the enclosing block. No implicit alpha conversion occurs.

## 2. Rules and finite axioms

Implication associates to the right. A,B,C below range over all formulas, with no restriction on quantifiers or rank.

| ID | Rule | Exact accepted formula or inference | Annotation |
| --- | --- | --- | --- |
| 0 | K | A -> B -> A | empty |
| 1 | S | (A -> B -> C) -> (A -> B) -> A -> C | empty |
| 2 | Peirce | ((A -> B) -> A) -> A | empty |
| 3 | EF | False -> A | empty |
| 4 | UI | All(x,A) -> A[t/x] | term-field count, then t |
| 5 | QK | All(x,A -> B) -> All(x,A) -> All(x,B) | empty |
| 6 | V | A -> All(x,A), x not free in A | empty |
| 7 | EQ | one exact closed equality axiom below | axiom index |
| 8 | Q | one exact closed Q axiom below | axiom index |
| 9 | MP | earlier A -> B, earlier A, conclude B | major index, minor index |
| 10 | GEN | earlier A, conclude All(x,A) | premise index, x |

All proof indices must be strictly smaller than the current row index. There are no hypothesis rows or open contexts. Thus GEN's premise is a theorem of the closed finite theory, even if that theorem has free variables. GEN is not restricted to closed formulas.

UI checks that t is free for x in A and that the displayed target is the literal substitution. At All(y,C), a binder y=x blocks substitution through the entire subtree. For y!=x, the checker rejects when y occurs in t and x occurs free in C. Otherwise it descends with the binder unchanged. A vacuous substitution is allowed even if the term contains y, because no occurrence is inserted.

Let x_i be Var(i). The six EQ axioms, indexed 0 through 5, are universally closed in the variable order shown:

0. forall x_0, x_0=x_0.
1. forall x_0,x_1, x_0=x_1 -> x_1=x_0.
2. forall x_0,x_1,x_2, x_0=x_1 -> x_1=x_2 -> x_0=x_2.
3. forall x_0,x_1, x_0=x_1 -> Sx_0=Sx_1.
4. forall x_0,x_1,x_2,x_3, x_0=x_2 -> x_1=x_3 -> x_0+x_1=x_2+x_3.
5. The same four-variable closure for multiplication.

The seven Q axioms, indexed 0 through 6, are:

0. forall x_0, Sx_0=0 -> False.
1. forall x_0,x_1, Sx_0=Sx_1 -> x_0=x_1.
2. forall x_0, x_0+0=x_0.
3. forall x_0,x_1, x_0+Sx_1=S(x_0+x_1).
4. forall x_0, x_0*0=0.
5. forall x_0,x_1, x_0*Sx_1=x_0*x_1+x_0.
6. forall x_0, (x_0=0 -> False) -> Exists(1,Sx_1=x_0).

Closures are nested with the first listed variable outermost. Equality orientation and the order of the two addition operands in Q5 are literal, not accepted modulo arithmetic laws. Other ordinary presentations require their own finite translations; the present identity comparison does not assume one.

MP permits a quantified intermediate formula A of arbitrary rank. Reusing an earlier line uses only its index. This is the Hilbert form of retaining unrestricted cuts and shared proof lines. There is no normalization or proof-tree expansion.

## 3. Framing and binary coding

A proof field list starts with its positive row count. Each row has a preceding field count. Its body is

    [rule ID, formula-field count, formula fields,
     annotation-field count, annotation fields].

Every block must end exactly. All declared counts are checked against the remaining input length before iterating. The whole proof has no trailing fields. A refutation is a valid proof whose last formula is exactly False.

For k>=1, gamma(k) is |k|-1 zero bits followed by k's ordinary binary representation. For m natural fields x_0,...,x_(m-1), the exact G code has binary representation

    1 gamma(m+1) gamma(x_0+1) ... gamma(x_(m-1)+1).

The initial one is mandatory; it preserves initial payload zeros. The gamma reader scans its leading zeros, reads the determined number of bits, and checks the input boundary. After reading the count it rejects counts larger than the remaining bit count. It consumes exactly m fields and then requires end of input. The integer zero is invalid. All loops depend on field counts or bit lengths, never the numeric value of a variable label.

The source checker has no artificial field, label-size, work, or depth cap. Its parser and syntax traversals are iterative. Host resource exhaustion is not caught and relabeled as Invalid. The mathematical predicate is the finite bounded specification, not a claim that Python has unlimited resources.

The default check_code(p) requires a refutation. The diagnostic flag require_refutation=False checks a theorem prefix and returns refutation=False when appropriate. It does not alter the default consistency predicate. No valid Q refutation is included in this packet.

## 4. The independent implementation and its correctness

The parser stores syntax nodes in an arena. Each node records its kind, constructor, interval in the original flat field stream, child indices, and optional variable label. A node is emitted after its children, so child indices are smaller. The parser uses an explicit stack of unfinished constructors. Each iteration either consumes another input field or completes a waiting constructor. It accepts exactly one complete syntax tree using the entire prescribed interval.

Literal tree equality compares the two original field intervals, first checking their kinds and lengths. Unique prefix parsing makes this equivalent to structural equality. It does not need to rebuild or duplicate either tree.

Free occurrence walks the stored child indices, skipping the body of a quantifier with the searched label. Term-label collection walks only the supplied term. For substitution, a stack holds source/target node pairs. A source Var(x) must match the entire supplied term's field interval. Other variables and Zero remain unchanged. Function, equality, and implication constructors must match and their children are queued. Quantifiers follow the precise UI equations in section 2. Induction on source-node height proves that acceptance is equivalent to the free-for substitution relation. Crucially, the checker compares a supplied target; it never expands A[t/x].

The four propositional schemas match fixed patterns, recording the node for each first metavariable occurrence and comparing subsequent occurrences literally. QK and V check their displayed binder/body equations. EQ/Q compare against the fixed serialized axiom arrays. MP and GEN check exact formulas and strict earlier indices. Thus induction over the row list proves:

    check_fields succeeds in prefix mode
      iff the fields are an annotated derivation in the exact H_Q system.

The last-formula test gives the corresponding refutation statement. The converse serializes the same derivation, with the same line order and indices. There is no semantic truth induction in this argument.

### Exact ordinary-consistency translation

Let Ref_H,G be the archived ordinary H_Q/G predicate, and let Ref_new be the bounded specification implemented here. Both directions use the identity map p->p:

    B proves forall p, Ref_new(p) iff Ref_H,G(p).

The gamma delimiter induction identifies the same fields. The prefix parser induction identifies the same typed trees. Free occurrence and substitution have identical defining equations, and each rule has the same annotation and equality conditions. A bounded row induction then proves both implications. Hence B proves Con_new(Q) iff Con_G(Q), with no growth in the proof-code value or its bit length. This claim concerns the specified ordinary Hilbert convention. It does not assert a weak-base comparison to Foundation's HFS proof quotation.

Calling this a syntactic soundness/completeness translation does not assert that B proves Q consistent. It says that the checker accepts exactly the chosen ordinary derivations, including any nonstandard refutation a model of B might contain.

## 5. Polynomial resources and a B proof

Put n=|p| and N=n+512. The margin covers the fixed axioms and schema patterns. A valid or rejected input has at most n decoded fields, at most n rows, at most n syntax nodes from the input, and labels of at most n bits. Counts exceeding the available input are rejected before their loops. Parser frames contain bounded indices, a finite tag, and a label already in the input.

Each literal-span comparison checks at most n fields of at most n bits. A free-occurrence query walks at most n nodes and compares labels of at most n bits. A substitution comparison visits at most n source nodes; at each quantifier it may perform a fresh free-occurrence scan, and at each substituted variable it may compare at most n fields. There are at most n UI rows. Even naive repeated scans, without hashes or memoization, therefore take a fixed polynomial in n. Hash-set operations in the executable are conveniences, not the resource proof: a scanned label list gives the same answers with a fixed polynomial bound.

For a concrete conservative arithmetic envelope, use fewer than 32N^4 records of at most 16 fields, each of at most 8N bits. This allows parser snapshots, syntax intervals, an explicit label list, equality/free-occurrence/substitution tables, and row outcomes. The packed data occupy at most 4096N^5 bits. Filling these records by nested bounded scans can be implemented within 2^20 N^12 bit operations using schoolbook binary comparisons and counters. This is an envelope for the specified bit-array implementation, not a measurement of CPython allocation costs or an exact literal TM clock.

For the table version, E(i,j) compares typed syntax nodes, F(i,v) records free occurrence for labels present in the input, and S(k,i,j) records the UI comparison for row k and source/target nodes i,j. They have at most N^2,N^2,N^3 entries. Their recurrences refer to smaller source-node indices. Invalid or dummy entries are false. The gamma parser, framing, and rule outcomes have similarly local finite equations.

All these arrays and a polynomial checking history are bounded by a fixed smash term in p. For example choose R_0=(p+2^512)^4096 and R_(j+1)=R_j#R_j for six fixed stages. Its binary length exceeds the displayed polynomial storage and history budgets. No variable number of smash iterations or unguarded 2^p is used.

With this common bound as a parameter, Delta0 induction on the number of filled entries constructs each canonical partial array and proves its local equations. Child-index induction proves its uniqueness. The parser-stack invariant identifies consumed prefixes; the free/substitution invariants are those in section 4; row induction identifies exactly the accepted derivations. This supplies both total bounded verification and the identity translation in B. It is the same ordinary proof convention on every code, not only codes on a definable cut.

## 6. An exact sweep/reset interface for the checker

The new executable instantiates the previously abstract verifier V. It is not itself an oblivious one-tape program. The following specifies an exact next interface at the circuit-checker level and names its remaining compilation obligations.

For each input length n, unroll the bounded bit-array implementation of section 5 into an acyclic Boolean circuit C_n. Use INPUT, ZERO, ONE, NOT, AND, OR gates with earlier-wire references. All rejection branches set a sticky reject bit; they do not stop the unrolled computation. The output is exactly the refutation-mode answer. An ordinary step-by-step Boolean simulation with a clock bounded by the section 5 polynomial gives a uniformly generated polynomial-size C_n. Correctness follows from the same local-state induction. A concrete generator and its netlists have not yet been written in this round.

Here is the fixed schedule once C_n is supplied. It is a record-address checker machine with explicit index registers, not a claim about binary-TM microsteps. Let g be its gate count. Use a workspace with W=n+2g+8 records, containing n input-bit records, g read-only gate records, g gate-value records, and eight boundary/control records. Candidate bits and gate records are immutable during verification. Gate values start at zero. Gate record i contains its tag and two source indices; unused operands point to a fixed zero record. INPUT gates point to the corresponding input-bit record.

For every gate i=0,...,g-1, perform these four complete outward-and-return sweeps over all W records. A round trip has exactly 2W record moves, starting and ending at the left boundary.

1. Select gate record i into the active tag and address registers.
2. Select the first operand value into its one-bit latch.
3. Select the second operand value into its one-bit latch, including for unary or constant gates.
4. Compute the tag's Boolean function, and write that bit at gate-value record i.

All selection tests run even when a gate ignores an operand. Return sweeps do no data-dependent work. After the g gates, perform one full round trip to copy the designated output bit to a persistent result latch, then one full round trip clearing all mutable gate values and operand/address latches. Keep only the candidate, C_n, and result latch. The verification/reset schedule is exactly

    2W(4g+2) record moves.

The result is inspected only after this schedule. Candidate acceptance, parsing failure, or a false arithmetic schema does not change its sweep count. A rejected candidate advances to the next binary word; the increment and its full reset sweep must also be counted when implementing an enumerator. At a new length, C_n must be generated or otherwise supplied by the fixed program, with its own exact timing. No external proof or netlist input is permitted in the eventual blank-start machine.

This schedule has specified semantics and an exact record-move count. A record selection or index update is not a unit-cost literal binary-TM operation. Its fields occupy O(log W) bits. Turning the selector registers, record comparisons, netlist generation, boundary detection, candidate increment, and reset into a fixed two-symbol one-tape program is still necessary. That compiler must preserve data-independent physical timing or provide a polynomial-time formula for its exact block length. No state count or literal clock follows from the record-move equation alone.

The recent dense-enumerator obstruction also remains relevant: a complete numeric enumeration using dense full histories cannot meet the full-B target merely because this verifier is feasible. This checker is useful for the succinct circuit-tableau architecture, or for a different architecture that escapes the proved numeric-enumeration/dense-history obstruction.

## 7. Meaningful bounded checks

The test run passed 25 valid theorem-prefix fixtures, covering every rule ID and every finite equality/Q axiom. Derived examples include S0+0=S0 by Q2, UI, and MP; generalization of a theorem containing a free variable; capture-free nested UI; shadowed and vacuous substitution; and an eight-line derivation using a quantified intermediate formula and reusing its earlier implication twice. Its exact G code and fields are saved in ordinary-q-quantified-prefix.json.

All 25 theorem prefixes are rejected when the default refutation requirement is enabled. There is no positive inconsistency witness. The 37 rejected mutations cover repeated-schema mismatches, capture, unauthorized alpha conversion, changed shadowed occurrences, wrong Q/equality indices and orientations, missing vacuity, reversed MP premises, self/future references, wrong GEN labels, framing errors, unknown tags, and malformed G codes.

The iterative checker also accepted a valid EF prefix containing 2,000 nested quantifiers and a valid prefix with 2,049-bit variable labels. These checks exercise the absence of a recursive-depth cap and avoid loops through label values. The 25 ordinary positives and 22 logical mutants were compared with the reviewed old implementation. That bounded agreement is a diagnostic, not the proof of the uniform identity theorem.

No Lean build, source-to-native proof compiler, literal TM allocation, or full-B halting equivalence was produced by this round.
