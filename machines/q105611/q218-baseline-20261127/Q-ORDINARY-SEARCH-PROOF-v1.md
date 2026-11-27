# Q105611: source and physical phase proof

This is an additive construction for the exact ordinary G_gamma predicate. Earlier frozen Q218 notes and full-history obstructions are unchanged.

The machine M is the literal file q_ordinary_search.tm. It has 105,611 working states, initial state 0, terminal state 105611, alphabet {0,1}, and one left/right move per transition. The initial tape is entirely zero and the initial head is at coordinate 0. Its table SHA256 is:

    7899f44e3bb934c44c4d3fbc4b77b8d92f2a62a1644edfcf9144afeb5eaae590

There is no external proof input, nondeterminism, proof oracle, or RAM primitive in this table. It enumerates nonnegative binary integers and checks each for an ordinary Q refutation.

The intended endpoint is

    B proves Con_Ggamma(Q) iff not exists D SH_M(D),

where B=IΔ0+Ω1 and SH is the exact generic segmented-circuit predicate in q218-interface-20261127/SEGMENTED-CIRCUIT-HALTING.md, with all 105612 controls including halt. This note supplies that paper's concrete checker, table, canonical phases and polynomial phase bound. It does not claim B-equivalence to existence of a full expanded literal history. SH checks every literal transition at its indexed coordinates, but its universally quantified coordinates need not form a separately materialized rectangular history in B.

## The exact ordinary checker

The fixed reference is q218-review-20261127/ordinary_q_input_verifier.py, SHA256 618ba424f7ab959cbf88ebe0f0c429d87d1103521df4f2205d73f0145c80f361. Its G_gamma integer packing is the leading marker followed by gamma(m+1) and the m words gamma(a_i+1), with exact consumption. Its ordinary syntax, eleven inference tags, six equality axioms and seven Q axioms are the previously pinned unrestricted Hilbert presentation. MP and GEN refer to earlier shared proof rows. The final formula must be literal False.

q_verifier_ram_builder.py emits q_verifier_ram.json, SHA256 28b437ca2a9a332139f7924564ebcda86b57786ba1725da0686979dd4da8dea8. This finite program has 895 instructions in 14 nonrecursive functions, 242 scalar registers and 11 arrays. Python is used only to emit this finite source. The machine does not execute Python.

The source correspondence is direct.

* gamma consumes the leading-one gamma word and subtracts one. Its counters advance only while consuming supplied bits. Main checks the declared number of fields against remaining input bits before any field-count loop.
* read and block maintain an explicit field cursor. A block length is checked against the remaining enclosing interval before addition or traversal. The number of proof rows is checked against the remaining supplied fields.
* parse uses explicit read/build frames and a result stack. Term and formula tags have exactly the reference arities. A build interns a padded triple (tag,a,b). An ALL node stores its label in a and body in b. No constructor creates an unprinted growing formula.
* node scans the existing arena for an identical triple, then appends exactly one triple if absent. Thus equality of node IDs is equality of the finite explicit syntax trees represented by them.
* free traverses the supplied tree, omitting the body of a quantifier whose binder equals the queried label.
* subst compares the supplied source and supplied target. At a variable it checks the replacement root or the unchanged variable. At a shadowing quantifier it requires the entire unchanged root. At a distinct binder y it rejects capture exactly when y occurs in the replacement term and x occurs freely in the source body. Calling free on the term is equivalent to membership in the reference term_labels list.
* Five fixed pattern routines implement K, S, Peirce, False elimination and QK. V checks its displayed shape and the free-variable guard. UI parses its actual term annotation and invokes subst. Equality and Q rows compare with the rigid fixed bank. MP and GEN retain strictly earlier references.
* Main restores the outer field cursor after UI's separate parse, appends the accepted row root, checks complete input consumption, and retains the final root==False guard.

The fixed bank has 75 interned triples. It is copied from the pinned reference at build time, including all thirteen exact closed formulas. No claim of arithmetic truth is needed to recognize these formulas.

## Binary representation and primitive compilation

q_ram_stack_compiler.mjs maps this finite program to q_verifier_vm.json, SHA256 617dc657237ebaaa2368e2c8b06765ee397d62736acb000c18f5d765e7440940. The output has 20,727 literal push/pop instructions on 279 stacks. Its only operations are

    push(stack, bit, successor)
    pop(stack, empty_successor, zero_successor, one_successor).

At the start of a candidate trial the persistent counter contains the minimal binary numeral for k, least significant bit first; zero is the empty counter. A preserved copy is reversed to make the input stream most significant bit first. Set n=|k|, with |0|=0. The trial makes a unary width marker of length W=n+16. Every scalar and array cell is a W-bit binary word. The unary marker counts bit positions, not the numerical value of a field.

All scalar values fit this width. A decoded field is below 2^n. All cursor values, legal array indices and node IDs are bounded by n+75, apart from fixed control constants. Additions concern already checked block lengths and cursors. The only arithmetic performed on a potentially large variable label is copying or comparison. No loop enumerates the label's numerical value.

The primitive invariants are as follows. Move reverses its consumed word onto its target. Copy reverses to a scratch stack, then restores the source while copying it. Increment and decrement scan the low-bit carry/borrow prefix and restore the replaced bits. Addition/subtraction use the two one-bit carry/borrow states, output to a reversed scratch word, then restore order. Comparison reads low bits first, so the last unequal bit determines the order. Left shift removes the former high bit and prepends the new low bit; actual executions never need its discarded bit.

Arrays append cells at the top, but get indexes chronologically from the oldest cell. Get reverses the whole array, scans complete W-bit cells, simultaneously restores every consumed bit to the original array, and copies the selected cell. It finally restores the remaining suffix. Pop consumes exactly W bits and reverses them to a scalar. Empty-array inspection restores its peeked bit. A malformed out-of-range access exhausts a finite array and rejects; it cannot make the scanner run through the numerical value of an absent index.

Calls use a separate finite return stack for each function. The actual call graph is acyclic: main calls row/parse/block/read/gamma; row calls the pattern routines, parse, subst and free; parse calls read and node; block calls read; subst calls free. No routine can reenter itself before its return is consumed. Every normal primitive return empties its private scan scratch. Rejection instead clears every stack except the counter, including unfinished calls, partial scans and partially restored arrays.

After rejection the counter increments in binary. Carry over trailing ones produces zero digits; the first zero becomes one; overflow appends a new high one. A fixed two-instruction trampoline pushes then pops a zero on an otherwise empty jump stack. The pop's three successors are the single PHASE instruction. Both startup and every rejected trial use this same trampoline.

## Literal tape and exact canonical boundary

build_q_ordinary_search.mjs uses the raw headerMachine(vm,'group','decode') output from efa1988-20261127/backend/research/header.mjs and the ordinary blockLoader(...,14) from backend/stored.mjs. It does not use a quotient, partial row mask, folding, dense ROM loader, or state optimization. The donor's arbitrary-file theorem and literal four-symbol/binary macro equations apply to this new finite instance.

The logical file alphabet is blank=00, delimiter=01, data-zero=10, data-one=11. Push shifts the suffix right by one logical cell, carrying the displaced symbol to the exterior blank. Pop shifts it left and clears the old endpoint. Seek counts the fixed stack number; return scans to the guard. A logical core step costs at most four binary moves. Header entry/return each costs 2h+2, where h=15 is the address width. Every live operation starts and ends at the same absolute home.

The exact loader and header metadata are in q_ordinary_search.metadata.json and q_ordinary_search.entries.json. The first delimiter is at H=-559. Loaded(k) has head -561, control 20818, candidate stack 0 holding k in the above encoding, and all other stacks empty. Its fixed previous-instruction address is 2471, written bit j at H-3-j. The fifteen address cells and the two guard cells are explicitly included. The immutable left debris consists of ones at every coordinate -615,...,-577. It must not be erased from the canonical definition. The raw body never accesses beyond the left end of its address window.

The finite blank initialization reaches Loaded(0) in exactly 8683 transitions. This includes the loader, boot and common trampoline; the complete tape was checked, not only the stack data.

For the generic theorem use A(0)=the virgin blank configuration, and A(k)=Loaded(k) for k>0. Phase zero consists of the fixed initializer followed by the candidate-zero rejection and increment to Loaded(1). The intermediate Loaded(0) is not called A(0). For k>0, a phase begins at Loaded(k). Since every canonical restart uses the same predecessor, the address residue is literally identical at all these boundaries. There is no ROM to preserve.

The exact PHASE instruction is reserved for this initialization/restart path in the emitted program. The full canonical row, rather than its control alone, determines a phase boundary.



## Explicit polynomial bounds

The following bounds deliberately exceed the implementation's costs. They are mathematical bounds for every input, including malformed inputs, rather than fitted runtimes. Define

    N = n+100,
    M(n) = 1000 N^2,
    U(n) = 10000000000 N^6,
    P(n) = 100 (U(n)+1) (M(n)+279+15+10) + 8683.

M bounds the total number of live stack bits. U bounds VM instructions in a complete candidate trial, including preparation, rejection cleanup and increment. P bounds literal binary moves from an authentic canonical start to halt or the next canonical start, with the fixed initializer paid as slack for every n. Every phase has positive duration.

For space, there are at most n supplied fields and n newly parsed constructor occurrences, in addition to the 75 fixed nodes. NT, NA and NB therefore have at most n+75 cells each. The previous-row array has at most n cells. Parser task frames use four cells per pending read/build task and at most 8n+8 cells. The parser root stack has at most n+75 cells. The free-variable work stack contains at most n+75 occurrences; substitution holds at most 2(n+75) cell entries. The two fixed axiom-index arrays contain thirteen cells. A conservative common bound is 20(n+100) array cells. Add 242 scalar words, the fixed return-address words, input/counter/width markers and the eight primitive scratch stacks. Reversal for array reads moves existing cells rather than duplicating the full array. The total is below M(n).

For termination it is essential to use printed occurrence trees. Every arena root was either produced from an explicit input subtree or belongs to the fixed bank. Interning equal subtrees does not create a compactly supplied tree with exponentially many occurrences. Its unfolded size is therefore at most n plus the fixed bank constant. Substitution compares existing roots and creates no new root. A free traversal is bounded by that printed occurrence count, including repeated visits to a shared node.

Here is an intentionally loose RAM-operation count. Parsing performs at most two read/build actions per supplied constructor and makes at most n intern requests. Each intern request scans at most n+75 triples. There are at most n rows. Each UI substitution traverses at most n+75 source occurrences and at most two free traversals of size n+75 per binder. All other row tests are fixed templates or bounded cursor/reference tests. Gamma parsing consumes input bits; declared counts are checked before their loops. Including fixed program paths, calls and constant-bank setup, fewer than

    1000000 (n+100)^4

RAM instructions execute. Early rejection can only shorten one of these finite scans; a large malformed numerical count cannot bypass the preceding remaining-length guard.

A scalar primitive copies, scans or restores a fixed number of W-bit words. An array primitive traverses at most its finite current cells; each skipped cell incurs one W-bit comparison/decrement and one W-bit copy/restore. The emitted loops perform fewer than 1000(n+100)^2 push/pop instructions per RAM instruction. Calls and return decoding have fixed finite width. Preparation initializes the 242 words and reverses the preserved counter; rejection clears at most M(n) bits; increment scans at most n+1 counter bits. These costs fit U(n), whose coefficient includes tenfold slack above the product of the preceding two bounds.

For the physical conversion, seeking, shifting and returning each traverse a bounded part of the current logical file. The four-symbol proof uses a fixed number of traversals and each logical step takes at most four binary moves. Header entry and return add 4h+4 moves. For this fixed program a bound of

    100 (M(n)+279+15+10)

literal moves per VM instruction covers all these scans, including delimiters and the guard. Multiplying by U(n)+1 and adding the fixed initializer gives P(n). The exact source constants can be increased without changing the statement. No exponentially large numeral is written in unary.

## Internal proof and segmented conclusion

All the preceding invariants are bounded statements about finite bitstrings, array cells, earlier references, cursors and literal table steps. Their quantifiers range over the displayed polynomial bit capacities. A fixed number of iterations of Ω1 supplies codes for those finite strings and for the polynomial-size local phase trace. Bounded induction verifies the primitive loops, the acyclic routine calls, the original explicit-syntax checks and the physical file shifts. This is a conventional source-level B proof, not an assertion that arbitrary polynomial-time facts are available without specifying their invariants.

Consequently B proves from a supplied k that this actual table, from its authentic A(k), either halts after checking Ref_Ggamma(k), or rejects it and reaches A(k+1), within P(|k|) moves. Acceptance and rejection are exactly those of the pinned reference checker. This assertion includes malformed k, the fixed blank phase zero, complete clearing, binary increment and head/address restoration.

Apply the generic segmented proof to these exact phases. Given Ref(p), bounded minimization chooses its least witness μ≤p. A single polynomial-size pair of circuits computes the local duration and physical row of phase j on binary j and its local step. The circuits simulate the actual table, so every microstep, scratch cell and address bit is included. Minimality proves every earlier phase rejects and its last row joins the next phase. It is not necessary to concatenate the μ+1 local histories inside B.

Conversely an arbitrary SH diagram may cut through phases. B takes the last exact canonical start among its bounded index positions, then compares the following polynomially many literal rows with the authentic phase just proved. Rejection would give a later canonical start; early termination would disagree with a live authentic configuration. The last phase must therefore accept an ordinary refutation. The proof does not trust the submitted block boundaries or require a polynomial-time global SH checker.

This establishes the intended displayed SH equivalence upon the independent source/phase and generic-predicate reviews. In the standard natural numbers, expanding a finite SH diagram gives the ordinary deterministic blank run, so the conventional machine's external halting behavior is the intended one. The stronger internal assertion that B can expand every such diagram into a full rectangular history is expressly not part of the result.

## Finite evidence and reproduction

q-ram-primitive-checks.json records 545 scalar/array/return differential tests. q-verifier-lowering-checks.json records 1592 full RAM comparisons against the pinned ordinary checker and 43 literal push/pop executions. The latter include test-only positive theorem prefixes exercising all eleven rule tags. In those tests the in-memory copy omits only the final root==False check; the production JSON and table retain that exact check. The longest positive VM fixture used 1,324,475,069 push/pop steps. No Q refutation was produced or assumed to exist by the tests.

The raw binary compiler checked 27,136 local core cases. Its fixed blank initializer was replayed and the entire loaded-zero tape checked, including left debris and the address window. Complete canonical trial replays are recorded separately. Independent source reviews and replay receipts are additive evidence; the universal claim rests on the stated source invariants, not on a finite test range. There is no Lean formalization.

The build/replay commands use Node without external packages:

    node q_ram_primitive_checks.mjs
    python q_verifier_ram_builder.py
    node check_q_verifier_lowering.mjs
    node build_q_ordinary_search.mjs
    node check_q_ordinary_physical.mjs

The fixture JSON is included so ordinary checker tests need not be regenerated. The Python builder reads the exact pinned reference for its fixed axiom triples and aborts on a hash mismatch. The donor compiler files and all generated artifacts must be carried with the packet at the relative paths used by the scripts.
