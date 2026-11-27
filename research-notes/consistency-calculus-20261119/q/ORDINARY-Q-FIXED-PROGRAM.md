# A fixed program for ordinary Q verification

19 November 2026. This instantiates the ordinary H_Q/G verifier in a small stated instruction language. It does not allocate a binary Turing machine or accept circuit-tableau halting as the campaign's intended halting predicate.

## Measured result

The complete program, including all six equality axioms and seven Q axioms, has:

| Quantity | Count |
| --- | ---: |
| First-order function definitions | 41 |
| Executable instruction forms in function bodies | 584 |
| Body expression nodes, including variable/literal uses | 1,120 |
| Complete AST nodes, including declarations and axiom data | 2,381 |
| Distinct symbols in the serialized symbol table | 99 |
| Exact serialized bits | 25,629 |
| Stored bytes, with three final zero padding bits | 3,204 |
| Readable UTF-8 complete source bytes, LF-normalized | 8,761 |

The binary program SHA256 is ff91427a6ae845d7106b4e12840f204344744e16d9d0c89bc20364ec1ffdcd7f. Its LF-normalized readable complete-source SHA256 is c4a776a9bf0e2945e5983dc9a6fe540e2b6c31a1e218cd9c40e2a7cb7871eb5d. On this Windows run the physical source uses CRLF, occupies 8,942 bytes, and has SHA256 aad96a5310e8749a20ec9a43f02b0cd3889cf7542452a786ddc4a47335887f01. The aggregate receipt pins physical file bytes. Newline normalization does not affect the parsed AST or binary program.

These are source-program counts. The evaluator, heap representation, continuation stack, binary arithmetic, input enumeration, blank startup, and literal two-symbol tape compiler are not included in a transition-state count. There is no justified conversion from 584 instruction forms or 3,204 bytes to a number of TM states.

## Exact instruction language

QIL values are natural numbers, nil, and ordered cons cells. Programs have named first-order functions, local bindings, conditionals, and immutable constant data. There are no closures, higher-order functions, dynamic evaluation, imported procedures, mutable dictionaries, or proof-checking primitives.

The eleven primitive operations are:

| Primitive | Meaning |
| --- | --- |
| nil? | Test for nil |
| nat? | Test for a natural number |
| cons | Construct an ordered pair |
| head, tail | Read the two fields of a cons cell; reject other inputs |
| add | Natural-number addition |
| sub | Truncated natural-number subtraction |
| half | Floor division by two |
| eqn, ltn | Natural equality and strict order, returning 0 or 1 |
| fail | Reject the input |

An instruction form is a primitive application, named function application, `if`, or `let`. `if` evaluates only its selected arm. `let` evaluates its value, then its body with the indicated local binding. Function applications evaluate arguments left to right. All type/arity violations reject or signal a malformed program. The 584 count includes every such form in the fixed bodies. It excludes variable references and numeric literals, which are included in the separate body-expression and full-AST counts.

The entry point is `verify(p,1)`, where p is the exact ordinary G proof code. The second argument 0 checks theorem prefixes solely for diagnostics. A machine searching for refutations must hardwire 1. The program contains the G bit decoder, natural-field framing, term and formula parsers, free-variable tests, literal substitution with capture checks, every logical rule check, finite axiom lookup, earlier-line lookup, and final False test. None is an interpreter primitive.

The readable body is ordinary_q_fixed.qil. The deterministic packager appends the thirteen exact axiom trees as numeric cons-list data, producing ordinary_q_fixed_complete.qil. The reference interpreter in qil_runtime.py uses an explicit continuation stack, so its source recursion does not impose a host recursive-call limit. It has a diagnostic expression budget; exhaustion raises BudgetExceeded and is never reported as logical rejection.

## Exact binary representation

The serialized file ordinary_q_fixed.qilb uses the QIL1 format. The bit length is recorded separately as 25,629; the last three bits of the byte container are zero padding.

1. Write the 32 ASCII bits of QIL1.
2. Write gamma(s+1), where s is the symbol-table size. Sort the distinct UTF-8 symbol strings lexicographically. For each, write gamma(byte_length+1) followed by its literal bytes.
3. Serialize the complete list of top-level forms in prefix order. A list is tag 00, gamma(length+1), then its children. A natural is tag 01 and gamma(value+1). A symbol is tag 10 and gamma(zero_based_index+1). Tag 11 is reserved and rejected.

Gamma has the exact Elias convention in ORDINARY-Q-CHECKER.md. The deserializer checks the magic, symbol ordering and uniqueness, bounds of symbol indices, exact bit consumption, byte framing, and zero padding. The packaging test proves a round trip by literal AST equality and executes the program reconstructed from the serialized bytes, not the separately parsed source.

The size includes symbol names and all finite axiom data. The format is an explicit conservative choice for reproducibility; its count is not claimed optimal.

## Why it preserves the ordinary checker

The program uses exactly the grammar, finite axioms, and eleven rule IDs in ORDINARY-Q-CHECKER.md. A parsed tree is an explicit list with a constructor tag and its children. Each parse function returns both its tree and the remaining fields; each enclosing block requires the remainder to be nil. Thus the original framing is preserved.

The functions free-t/free-f have the ordinary free-occurrence equations. sub-t/sub-f compare the supplied target against the literal substitution. At a shadowing binder they compare the unchanged subtree. At a distinct binder they reject precisely when its label is free in the substitution term and the replaced label is free in the body. No alpha-renaming or substitution oracle is used.

Each ax-* function checks its named schema, and rule-MP/rule-GEN check strict earlier indices. Earlier formulas are held in a reversed list, so an original zero-based reference j at row i is read at index i-1-j. Both range checks occur before that subtraction/indexing. Reusing a reference does not expand the referenced proof. Formula rank is unrestricted.

The proof loop rejects malformed rows or an invalid rule and accepts only after consuming all declared rows and all fields. In refutation mode it additionally compares the final formula with the one-element False tree. Therefore the same structural and row inductions used for the independent flat checker give the source-level identity comparison to ordinary Con_G(Q). Independent review of this additional QIL implementation remains appropriate before promoting its uniform source correctness beyond the present paper analysis and bounded execution checks.

## Polynomial implementation condition

The source program recurses through input bits, explicit field lists, or finite syntax trees. Count-controlled list traversals first compare their count with the supplied list length. It never traverses the numeric value of a variable label. Substitution compares a supplied target instead of constructing its expanded tree. Repeated scans and copied list prefixes are polynomially many in |p|.

For a B implementation, cons cells must be stored in a flat bounded heap with binary node indices, tags, and payload fields. The fixed first-order call frames and continuations must likewise use bounded flat records. There is no requirement to encode each nested list using iterated numeric Cantor pairing. Doing the latter could reintroduce the growth problem this design is intended to avoid. A sufficiently generous fixed polynomial bound on the heap and interpreter trace has a code bounded by a fixed smash term, as in ORDINARY-Q-CHECKER.md.

This explains how the source verifier remains feasible. It is not yet a verified flat-heap interpreter or literal compiler. The next concrete lowering is to replace the eleven primitives and first-order call frames by an explicit bounded binary-array interpreter, preserve its polynomial bounds, and then choose an exact data-independent physical schedule. That interpreter would need to be included in any eventual machine count.

## Bounded execution and limits

package_qil.py reproduced the binary program and ran 41 cases through its deserialized form: 24 accepted theorem prefixes and 17 rejected malformed or logically invalid candidates. All eleven rule kinds and all thirteen finite axioms are exercised. Cases include actual UI/MP/GEN arithmetic derivation, the quantified shared-lemma proof, capture-free/shadowed/vacuous substitution, capture, incorrect schemas, reversed or self-referencing MP, wrong GEN, and malformed G codes. Every accepted theorem prefix returned false in refutation mode. No Q refutation was constructed.

The independent root review of the separate flat checker is pinned in review/q-checker-substitution-review.json. Its recursive AST oracle passed 3,640 valid substitutions, 392 capture rejections, 798 omitted-substitution rejections, and 3,640 changed-constructor rejections.

Root subsequently read the complete QIL program, interpreter, and packager, and independently exercised the deserialized QIL program. Its review/qil-independent-review.json checks all thirteen exact axiom trees, 4,096 G codes with 83 valid decodings and 4,013 rejections, and the same four substitution suites through sub-f against a separate recursive oracle. This is independent source and bounded semantic review, not a literal binary-machine proof.

The dense-enumerator obstruction is unchanged. A feasible ordinary checker does not make numeric exhaustive enumeration with dense histories B-equivalent to ordinary Con(Q). Circuit-tableau halting remains an explicitly unaccepted research encoding, pending the intended-predicate decision and literal construction. No TM state estimate, full-B dense equivalence, or new halting-predicate acceptance is claimed here.
