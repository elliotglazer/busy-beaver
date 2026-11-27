# Independent acceptance of the 105,611-state Q machine

Date: 27 November 2026. This is an additive source and artifact review. Earlier full-history results, rejected implementations and frozen snapshots remain unchanged.

## Result and exact scope

I accept, at conventional paper-proof level, the following statement for the concrete deterministic binary blank-tape table E:

    B proves: Con_Ggamma(Q) iff there is no D satisfying SH_E(D).

Here B is IΔ0+Ω1 with its conservative bounded-induction/smash presentation, G_gamma is the already reviewed ordinary unrestricted first-order Q proof predicate, and SH is exactly the generic segmented-circuit history predicate pinned below. The table is q_ordinary_search.tm, SHA256 7899f44e3bb934c44c4d3fbc4b77b8d92f2a62a1644edfcf9144afeb5eaae590. Its 105,611 working states start at 0; 105611 is the terminal control. There are 211,222 binary transition rows, each with one write and one left/right move.

This accepts the local source-to-table phase theorem required by the previously reviewed segmented theorem. It does not certify a Lean derivation or a serialized B proof. It does not assert that B can turn every segmented diagram into a separately coded full literal history. In the standard natural numbers SH describes the usual finite deterministic blank computation. Within B this distinction remains material.

## Frozen review inputs

The attached snapshot records byte lengths and hashes for every source and test used here. Principal pins are:

- Ordinary input checker: ordinary_q_input_verifier.py, 618ba424f7ab959cbf88ebe0f0c429d87d1103521df4f2205d73f0145c80f361.
- RAM builder: q_verifier_ram_builder.py, 04d1025c1d41b1f1825359ff40f19bd286091324ea4bc3e0258e5a0971f86441.
- RAM specification: q_verifier_ram.json, 28b437ca2a9a332139f7924564ebcda86b57786ba1725da0686979dd4da8dea8.
- Bit-stack compiler: q_ram_stack_compiler.mjs, 4046b6b23bc87d8333b6c26ee855c68d146d952c4250eaae817fb42135c5157f.
- Stack program: q_verifier_vm.json, 617dc657237ebaaa2368e2c8b06765ee397d62736acb000c18f5d765e7440940.
- Source/phase paper: Q-ORDINARY-SEARCH-PROOF-v1.md, 0925a77c40324d3ce28d078f04027b3c4667914033eceb1679d1e938c961f207.
- Generic segmented theorem: SEGMENTED-CIRCUIT-HALTING.md, 14797e077cbc1bc9be7d604642822e9ae496bca698d12f94ac0aae8039522f98.
- Production binding: PRODUCTION-Q-SEGMENTED-BINDING.md, f801a3083f2b1c840daec9860d51049e96e42692f24a128486ab7efc41a6ef06.

The prior ordinary-Gamma comparison and machine-notions reviews supply the proof-predicate and generic SH interfaces. The present audit does not silently replace ordinary Q by a restricted calculus.

## Ordinary checker fidelity

The RAM builder preserves exact gamma framing, block extents, explicit term/formula arities and complete input consumption. The arena interns only a supplied explicit subtree or a fixed axiom subtree. Equality of its IDs is structural equality of those trees.

I compared all eleven rule tags. K, S, Peirce, False elimination and QK use the exact displayed shapes; V checks free-variable absence. UI parses its actual term annotation and compares the exact capture-safe substitution, including vacuous cases, shadowing at the substituted binder, and inactive branches. MP uses two strictly earlier rows with the exact major antecedent and consequent. GEN uses its earlier row and displayed binder, without adding an eigenvariable restriction to theorem generalization. All six equality and seven Q heads are the reference's rigid formulas. An alpha-renamed head is not silently accepted as that literal axiom.

The production main routine checks the final root against literal FALSE, node 1. Tests of positive theorem prefixes change only that final guard in an in-memory clone. Neither the production JSON nor the emitted table has a prefix-acceptance mode.

Each callee has its own register namespace, apart from the explicitly shared cursor/arena fields. The fourteen actual functions have an acyclic call graph. The UI parser restores the enclosing row cursor before continuing. Free-variable and substitution work use distinct stacks. A failed branch always enters rejection cleanup.

## Binary compiler and canonical phases

The binary-RAM words have width w=n+16, where n is the input candidate's bit length and zero has length 0. Decoded fields are below 2^n; cursors, row counts and arena indices are at most n+75. Labels are only copied or compared, never used as numeric loop counts.

I reviewed copy/reversal, carry/borrow, arithmetic, last-differing-bit comparison, oldest-cell array get, newest-cell pop, per-function return stacks, reject cleanup and counter increment. An out-of-range array get rejects when the actual array is exhausted; it does not count down an arbitrary absent numerical index. All work stacks, including abandoned call frames, are cleared before restart.

The raw donor is headerMachine(vm,'group','decode'), followed by blockLoader with width 14. The four-symbol stack operations preserve the contiguous delimiter/payload file and erase the displaced old endpoint after a pop. Their binary realization preserves the literal writes, moves and head alignment. The header emits the current opcode address, performs the operation, then decodes that same address and the returned result. Both startup and rejection pass through the same fixed pop-to-PHASE trampoline.

Write V for the virgin blank row and L(k) for the restored physical entry. L(k) has control 20818, head -561 and wide-file home -559. Its candidate stack is minimal binary with the least significant bit first; all other stacks are empty. Header bit i of address 2471 occupies -562-i. The 39 immutable loader bits at -615 through -577 are part of every L(k). Every other exterior bit is zero. The two crossing cells are zero.

The exact initializer V to L(0) has 8683 steps. The source paper instead calls virgin V its A(0), merging initialization with trial 0; for k>0 its A(k) is L(k). These are compatible decompositions of the same run. The production segmented construction uses a separate initializer segment and K=mu+2 segments. No identification of virgin blank with loaded zero is permitted.

## Polynomial bounds inside B

Put N=n+100. I accept the displayed conservative bounds:

    M(n)=1000 N^2
    U(n)=10^10 N^6
    P(n)=100 (U(n)+1)(M(n)+279+15+10)+8683.

M bounds live stack bits, U bounds bit-stack operations per complete trial, and P bounds literal moves to halt or the next canonical entry, paying initialization as fixed slack.

The important measure is the printed occurrence tree, not only the number of interned nodes. Every traversed root has an explicit input-tree representative of at most n occurrences, or a fixed bank representative. Thus revisiting a shared arena node through two parents is charged to two already supplied occurrences. No operation constructs a succinct new formula whose unfolding could be exponentially larger. Free traverses one such tree; substitution traverses one source tree and makes at most two such free traversals at each binder.

At most n input fields and n parsed constructor occurrences are stored. The three arena arrays have at most n+75 cells each. Parser, row, free and substitution stacks have linear cell counts; 20N cells covers their simultaneous total. The 242 scalar words, bounded return frames, input, candidate, width marker and primitive scratch fit within M. Array reversal moves the stored cells; it does not duplicate a whole array.

The fixed instruction paths, at most n rows, explicit-tree traversals and at most n interning scans are covered by 10^6 N^4 RAM instructions. Counts are bounded against remaining input before their loops. Early rejection does not introduce a new unbounded loop.

For a worst-case array get, the current array has at most 20N cells. A skipped cell costs fewer than 30w push/pop steps, including word comparison, decrement and restoration, with additional linear setup and final restoration. The loose 1000N^2 bound per RAM instruction covers this and the simpler scalar operations. Preparation and cleanup fit in the remaining factor-ten margin in U.

At the physical layer, a pop uses a seek, a three-part left shift and a return, bounded by five traversals of the current logical file plus fixed endpoints. Push is cheaper. Each logical step needs at most four binary moves. Header entry and return add 4h+4 moves, h=15. The factor 100 times the bit-file, delimiters and header bound has ample slack.

These are bounded prefix invariants over explicit strings and arrays. A fixed number of Ω1 length-growth iterations supplies the polynomial-bit local traces and scratch tables. Bounded induction handles the finite loops, explicit syntax trees, earlier proof references, scalar arithmetic, file shifts and the literal table simulation. No induction on an unbounded truth predicate, generic polynomial-time totality assumption, or unary allocation of a large decoded label is used.

## Exact artifact and independent checks

The independent checks reconstruct the RAM builder in memory, omitting only its final file-write/report; its 25,500 bytes match exactly. Compiling that RAM reproduces the VM bytes. Rebuilding the raw header and loader reproduces every packed action. Every textual row is parsed independently and compared with that action, including destination bounds and the single transition into halt.

An independent sparse-tape replay of the first 8683 literal moves compares all 326 nonzero cells with the predetermined full L(0), not a mask inferred from that replay. It finds no earlier complete L(0).

Additional independent tests give:

- 37 semantic cases, 74 RAM executions, including 28 positive theorem prefixes, all rigid heads and logical rules, malformed captures, shadowing, large labels and bad references. Every scalar write is checked against n+16 bits.
- 67 cleanup/return checks, including three distinct return addresses, nested return frames and 65 complete restored phases with deliberately dirty rejection paths.
- Exact source-to-RAM-to-VM-to-binary artifact reconstruction.

The cleanup receipt's 897 dirtyResetControlVisits are visits while resetting, not 897 distinct rejected candidates. The initial builder byte test used LF where the actual Windows builder emits CRLF; correcting the harness's serialization resolved that assertion without changing production files.

Parent and peer literal replays through later complete production phases provide additional evidence, but are not substituted for the source proof. No accepting ordinary Q refutation fixture exists or is assumed.

## Remaining limits

The accepted theorem is a source-level B argument tied to these bytes. Its formal arithmetic derivation and full compiler correctness are not kernel-checked. The preceding ordinary-predicate equivalence and generic SH proof retain their stated paper-review status. There is no missing external oracle, unspecified verifier, state optimization or unbound local-time contract in the accepted construction.

This result solves the segmented-history version for an actual finite binary table. It does not solve the earlier full-explicit-history calibration, nor establish the corresponding conventional full-history Busy Beaver independence statement inside B.
