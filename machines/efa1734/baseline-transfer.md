# EFA1887: ordinary consistency and full literal histories

Date: 2026-11-27. This is an additive author proof and executable certificate. The inherited EFA1922 source proof was independently reviewed. The new 1887-state transfer below has passed a separately written literal startup/window checker; review of this new paper by another researcher is still pending.

## Exact endpoint

Let EFA1 be the exact ordinary first-order binary-power presentation in the frozen EFA1922 manuscript and its included ordinary-proof/efa9840 source. Formulas and cuts are unrestricted, and proofs may cite earlier lines. Let Con(EFA1) be its ordinary proof-list consistency statement. The source specification is byte-for-byte unchanged, SHA256 68c9ea5307d243d81dd75496945ecfb73a73f3da39a35e46d0b09d7ecd690eaf, with the same 61 clauses and both ordinary proof conversions. No different consistency criterion is introduced.

The proposed transferred theorem is

    EFA1 proves Con(EFA1) iff there is no full literal halting history of M1887.

M1887 is efa1887.tm, SHA256 7811e5ddd9ae66db50d2a7544bcfb77abab0a8d0462a93ae6abb3325622814d4. It has 1887 working states, start 0, terminal 1887, two tape symbols, and 3774 printed transitions. The head starts at 0 on the all-zero two-way tape. The terminal has no outgoing transitions.

This is a conventional written arithmetic proof, not a Lean theorem or a serialized formal derivation. It uses the conventional full-history predicate throughout. There are no circuit-compressed histories in this result.

## Explicit relation to the reviewed baseline

The reviewed EFA1922 table hashes to e9de5aaa6217c1b21e9153453be2c3ec2ca777e1cb9c03b1700b140bd45fc6bf; its source manifest is a4b9e4e176fd844c20ee66209861deb3672fb4781fec3d5680aeeaaed1fa159c. The complete implementation proof efa1922.tex hashes to 88445ac8fe3c074ca3bd5842a59e5ca6365239599c18c15b5ed6fee413411174. Copies of that proof, the complete PDF, the original ordinary-proof manuscript, the prior review and exact compiler are under reviewed1922/.

There are exactly two semantic source edits, printed in baseline-to-candidate.patch. The compiler can reverse selected children in the fixed prefix tree, and vm.mjs selects only bit 8 of that option. This exchanges the two leaves below prefix 1000: E changes from 10001 to 10000, and Q changes from 10000 to 10001. Every other leaf and every raw unary C operand is unchanged. The execution decoder and the skipping decoder are built from that same tree.

verify-transfer.mjs imports the actual reviewed compiler, checks its hash and the source hash, and checks that the new compiler with option zero reproduces the exact old program, records, bootstrap, initial image, entry and code table. It then checks the sole E/Q exchange, equality of all primitive record images, all record lengths, and the fixed 121-instruction, 11-stack, 7252-ROM-bit and 40-bootstrap-bit parameters. The bytecode emitter also decodes every generated record and compares its primitive stream.

For an arbitrary finite candidate, relate positions in the two fixed ROM streams by record number and codeword number. At related positions the decoded operation and unary operand are identical. Literal words push identical strings; C restores the identical chosen parameter field; Q compares the same trees; G adds the same goal; E dispatches under the same condition. The same relation holds while skipping because both skip trees use the exchanged leaves. All data stacks, remaining candidate bits and pending goals are equal at corresponding codeword boundaries. Induction over consumed codewords proves identical trial verdicts and identical proof annotations.

The fixed 40-bit initialization still expands to the reversed 23 goal bits followed by G,E. Setup copies the counter to candidate input and runs that initialization. Every subsequent nonempty-goal dispatch skips it before selecting one of the same 61 true records. It is neither selectable as a clause nor recorded as a proof node. All rejection cleanup and retained-field arguments are unchanged. Thus this finite re-encoding preserves both directions of the ordinary consistency calibration, including malformed candidates and unused trailing input. This paragraph supplies the general argument; the finite fixtures are not a replacement for it.

## New physical quotient certificate

The exchanged raw table has 2341 working controls. It uses the unchanged 1065-control raw engine, the 1176-control dense printer and the 100-control converter. Its exact observed-row mask is mask.bin, SHA256 21f9ff501945233d2dd672d7c9cca3cf65b441a1928cc96a55aa39af875f24df. The raw action-array hash is 64a18f398c72eb30535a29b9e6307de0ac84fd160c7a38acf4ec8c7f056074b3, serialized as the native Int32 byte array recorded in receipt.json. The portable binding is the source reconstruction and literal map equations, not that platform-specific byte serialization alone.

map.json, SHA256 67bf3d730792b39de28f7f883ce7067c6cfb124d77fcd24e094d9454098647d7, gives a total class assignment on every covered raw working state. Uncovered states have -1. Every covered image is a working state below 1887, every final working state occurs, and raw halt is separately mapped to 1887. In particular the start maps to zero and no covered working state maps to halt.

For each of the 3922 covered raw rows (q,b), let its raw action be (w,d,r). The literal candidate row (map(q),b) is checked to equal (w,d,map(r)), with the separate halt convention. The quotient finder uses reversible union operations: when two observed rows overlap it requires identical write/direction and recursively identifies their targets; any conflict with output bits, directions or terminal separation rolls the whole attempted union back. This search is only a way to find the map. Correctness uses the final finite equations, checked independently of the union algorithm.

The earlier arbitrary-file proof places every raw execution row in the covered set: cold start/boot, all entry address overwrites, every feasible return, and the local four-symbol core windows. It applies to the exchanged raw compiler because its high-level source has the same fixed interface, and all finite entry/return/core instances are rechecked. Induction on physical transitions therefore preserves the complete tape and head exactly, replacing only the working control by its map. At any reached raw halt the final machine halts on the same step. Conversely, no image of a reached raw working state can be terminal. There is no slowdown or macrostep identification in this quotient.

For clarity about the reverse implication inside EFA1: given a literal M1887 history of duration t, EFA1 can construct the elementary bounded raw simulation for t steps. Until either trace first halts, the covered-row equations force identical tapes, heads and related controls. A raw halt earlier than t would contradict the supplied history's nonterminal intermediate rows. A final M1887 halt cannot be the image of a covered raw working control. Thus the raw run halts at t. The frozen source extractor then yields an ordinary EFA1 refutation. This uses exponentiation to allocate full bounded traces, which is available in EFA1.

## Full-history encoding and resource bounds

The encoding is exactly the EFA1922 convention, with only the literal final control and working-state bounds changed to 1887. For duration t, write 1^ell 0 and the ell-bit binary t+1, where ell=floor(log2(t+1))+1, followed by t+1 complete configuration rows. A row contains all 2t+1 tape bits at positions [-t,t], a one-hot head marker of length 2t+1, and twelve control bits. Its width remains 4t+14. The word w is encoded as 2^|w|+value_2(w), MSB first. Check the blank initial row, every individual table transition, nonterminal intermediate controls, and the terminal final row. The complete code is below 2^{20(t+2)^2}. Twelve control bits are retained even though fewer would suffice.

Set R=7252, N=121 and K=366. For script length L retain the reviewed bounds

    M(L)=32(R+K+100)(L+2)^2,
    T(L)=100(N+1)^2(R+1)(L+4)(M(L)+3),
    U(L)=100(M(L)+40)(T(L)+1).

Every record and bootstrap length is unchanged. The source's bounded trial and malformed-input invariants therefore retain those majorants after the E/Q re-encoding. The exact cold-start duration is now B=106149059. Use t(L)=B+2+2^{L+1}U(L). The fixed elementary ordinary-proof-to-script transformation from the reviewed source composes with this bound and the full-history encoding in EFA1. Enumeration remains the same actual deterministic blank search, not a machine taking a proof as extra input.

For the converse retain D(t)=106149059+2+100(t+2)(7264+t+40). The initial logical file has 7264 symbols, and a supplied t-step physical history permits the same bounded replay/extraction argument from the frozen proof. The quotient changes neither physical duration nor tape contents. No formula rank, proof-tree-size restriction, witness compression assumption or change of proof sharing is used.

## Reproduction and finite evidence

Run node verify-transfer.mjs, node rebuild.mjs, node semantic.mjs, node independent.mjs and node verify-corruptions.mjs, with no external modules or network. Rebuild reproduces the exact printed table and raw-state map from raw merge order seed 140. The separate signed-coordinate checker does not import quotient.mjs. It reconstructs the raw source, parses every printed transition, replays all 106149059 startup moves and two boot moves, and checks the projected action at every step. It independently reconstructs all 15488 emission cases, 237 feasible returns and 816 core windows, yielding exactly the stored mask. It confirms all 1887 working images and exactly one covered halt row. A deliberately corrupted initial write is rejected.

The unchanged semantic checker passes all 61 clause images, 366 instantiated records, 732 malformed/truncated cases, 180 pool cases, 24 tree parses, 30 resets, 20 bootstrap cases and ten ordinary-EFA witness fixtures and controls. These checks bind the finite implementation; the unbounded source invariants above establish the theorem.

The search was bounded: 512 deterministic raw merge orders for the exchanged source, and separately 512 for the exact reviewed source. The best exchanged-source result was 1887 at seed 140. The direct reviewed-source result was 1894 at seed 289; its sibling packet has no codeword change. Neither result is a minimality claim. The two legacy exact-target fold orders were also inspected, and the initial quick search was 12 trials. Those exploratory files remain outside this frozen candidate.
