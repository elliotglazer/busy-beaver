# Independent review of the Q218 weak-base obstruction

27 November 2026. Reviewer: q218_review. The current goal is a binary blank-tape machine with at most 218 working states for which B = I-Delta0 + Omega1 proves nonhalting equivalent to ordinary Con_G(Q). This review does not weaken that goal. It reviews paper arguments, not a Lean certificate.

## Result and scope

I accept the mathematical arguments in q183-20261127/REPORT.md and FLAT-EXTRACTION.md, with the presentation assumptions below and the existing pinned literal source contracts. Together they exclude upgrading the original Q218 table to the requested ordinary consistency equivalence over B using its stated flat explicit history predicate.

This is a result about the original table and its native proof calculus. It is not a lower bound of 219 states, and does not exclude a different machine with 218 or fewer states. It does not change the established PRA proof for the original machine.

A general design consequence also follows: replacing the native formula coding by flat syntax while retaining a fixed unary-register proof-search architecture does not suffice when formula values remain polynomially bounded in elapsed time and the machine's accepting runs yield polynomially many sound proof rows. The required argument is stated below.

## Fixed arithmetic and proof conventions

Use the conservative finite-language expansion of B to the conventional full S2=T2 presentation, with the entire bounded-induction scheme. No finite axiomatization is assumed, and S2 is not being replaced by S1_2. Ordinary formulas are printed explicitly, with binary numerals and Hilbert proof lines referring to earlier lines. Assume B is externally consistent. The Q predicate is the campaign's unrestricted ordinary G predicate, including arbitrary first-order formulas. B-PRESENTATION.md states the language expansion and exact source hypotheses.

The previously pinned feasible proof-presentation comparisons are retained. The crucial direction is the B theorem that a B refutation yields a G-refutation of Q. Buss, section 4.3.1, explicitly states the internal consistency implication Con(Q) -> Con(S2), already over S1_2 and I-Delta0+Omega1. Merely external equiconsistency would not justify this step.

Parikh bounding applies to the bounded-matrix existence implications in the finite smash language. Every fixed term in that language has polynomial growth in bit length. Pudlak's Theorem 3.1(1) supplies a positive-power lower bound on ordinary B proofs of finite self-consistency through proof length n. His proof convention permits earlier-line reuse and explicit formula trees.

I checked these source statements directly:
- https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf
- https://users.math.cas.cz/~pudlak/inco.pdf

The following deductions are this campaign's arguments, not assertions quoted from those sources.

## Native consistency argument

The original P218 packet has its exact nine native heads, MP and GEN, the original TEM gate, the selected root0 convention and the bounded twelve-field format. The numerical formula constructors are quadratic Cantor constructors.

1. The explicit CADJ model works on the entire arithmetic universe.

For x >= 2, parse its binary expansion as marker, color, and a wire of first-match key/bit records. For x = 0 or 1 the color and record list are zero. A malformed wire has an empty record list. Every parsed key has strictly fewer bits than its owner. Define R(x,u) as the xor of the two colors and x's first matching record bit, defaulting to zero.

No record of x can name x, so B proves R(x,x) is false. To construct z from x,y, flip x's color, prepend a record for y carrying c(x) xor c(y), and retain x's valid record wire. This gives R(z,y), and for u != y gives R(z,u) iff not R(x,u). The equations include u = z. If x's wire is valid, z retains it and is longer than x; if it is malformed, x's lookup is identically zero. In both cases z is longer than y, has no self-key, and the displayed complement identity follows. The construction uses O(|x|+|y|) bits and polynomial-time scans. Its totality and identities are bounded-induction arguments in B.

Literal equality supplies both congruences and symmetry. Thus this is a B-verifiable model of every fixed native nonlogical axiom on all natural values, without a carrier-enumeration or a total exponentiation assumption.

2. The formula depth bound uses bit length correctly.

For every positive formula child v, its parent A satisfies A >= 2v^2, hence |A| >= 2|v|. Zero is terminal. Atom labels are not formula children. Therefore the decoded logical depth is at most 1 + floor(log2(max(1,|A|))). Both numerical aliases are paid: code 0 is truth and I(0,0)=0 agrees with truth implies truth; code 1 is falsity and R(0,0)=1 agrees with the model's false diagonal.

For a valid supplied packet X, the exact power and width witnesses give w and the row count O(|X|+1), while each conclusion has bit length at most w. These bounds are conditional on powers already present in the packet, not a use of unrestricted exponentiation in B.

3. The finite truth and proof-length construction passes the size audit.

For each standard depth d, signed evaluation states support a game predicate with one recursive occurrence:
G_(j+1)(s) = exists u forall v exists w (Next(s,u,v,w) and G_j(w)).
The fixed transition graph handles implication choices, quantified assignments and persistent terminal states. Its totality is feasible; new quantified assignment values need not be bounded by the formula code.

Expanding the formula gives polynomial tree size in j. External induction on j proves compositionality, signed duality, persistence and assignment agreement, reusing previous proof lines. Native heads require only constant context-depth slack and the exact two alias comparisons. The CADJ model supplies the gate. MP and GEN preserve validity for all assignments.

For a packet with at most m rows, the unbounded semantic assertion Phi(i) is not used in a B induction axiom. Instead externally construct the doubling lemmas forall a (Phi(a) -> Phi(a+2^j)), using two references to the preceding lemma. Binary numerals and the printed formulas have polynomial size in d+log(m+2). Hence finite native consistency through packet bit length s has B proofs of length polynomial in log(s+2).

4. The contradiction uses the correct length variable.

If B proved ordinary Q refutability -> exists X P218(X,1), compose with B-to-Q refutability and apply Parikh bounding. There would be a fixed polynomial P such that a self-refutation u produces a native refutation X of bit length at most P(|u|+2). For each standard n, the preceding finite soundness proof at s=P(n+2) would yield an ordinary B proof of finite Con_B(n) of polylogarithmic length. This contradicts the checked positive-power lower bound. The numerical code u is not confused with its bit length.

## Literal flat-history extraction

I read the underlying native-trace-expansion and source-command-execution arguments, the exact native decoder and rule proof, the exact packet definition, the source-halt annotation proof, and the existing guarded physical-history construction. The earlier acceptance receipt is provenance rather than a substitute for those arguments.

A supplied rectangular history D has t <= |D| steps. Its explicit size pays for every polynomial-in-t auxiliary array via a fixed smash term.

- The fixed 128704-step startup can be checked and compared with D in B. Its endpoint has source site 50, logical registers [4,0,0,0,0,0,0,0,0], padding 13 and full unary file weight 193.
- Following at most t+1 source instructions keeps the logical registers at most 4+t. The actual full file, including spare fields, has weight at most 193+4j and padding at most 13+j. These are the literal append-one increment and decrement effects, not a projection that discards spare cells.
- The pinned symbolic contracts expand into positive physical segments of length at most 65536*(padding+weight+1024). Their actual scan invariants and fixed branch equations can be repeated by bounded induction with D paying for capacities. The resulting full prefix has polynomially many tape bits and rows.
- If all t+1 source steps were nonhalting, their positive physical segments would extend beyond D's terminal configuration. Determinism excludes this. Thus B extracts a source halt within t+1 instructions.

The source-to-command argument needs a further bound; it cannot use unbounded PRA macro totality. The reviewed command proof supplies f^[4702](b), f(b)=100(b+1)^3. Since 4702 is fixed, this is a fixed polynomial in b. At each actual source boundary b is polynomially bounded in t. The fetch proof has its own fixed cubic bound. Construct and compare each next segment with the retained source history; a nonhalting segment cannot cross the first source halt. Positive cursor advances give at most t+1 command updates, with bounded arrays throughout.

The original annotation proof supplies exact AX, MP, GEN, stack, and SHIFT rules. The numerical cache needs no proof. Empty-stack decoding uses the fixed proof of truth and handles pairing(0,0)=0. The test t+h=1 selects either the top or cached proof of code 1. No source semantic truth assumption is used.

The added bounded construction for stack suffix values is necessary and correct. It avoids claiming that an arbitrary unbounded Cantor fold is feasible. At each boundary the actual stack value is bounded by the supplied source horizon. Existing suffixes are at most that value; each update prepends only a fixed number of entries. B can retain and check those suffix equations with the same polynomial capacity.

There are polynomially many exact twelve-field proof rows, with polynomially bounded numerical fields. The final packing powers have polynomial bit length in |D| and therefore exist under a fixed smash bound. The original root0 and reserved-field conventions remain intact. This gives:
B proves FlatHalt218(D) -> exists X P218(X,1).

Together with the preceding obstruction, the original literal table cannot have the requested forward implication in B under this flat convention.

## Additional restriction on unary proof-search repairs

Suppose a proposed fixed unary-register machine has the following B-verifiable properties:

- A supplied accepting flat run of duration t yields at most t^c sound proof rows, for fixed c.
- Every emitted formula is a flat explicit syntax code whose numerical value is at most t^c.
- The proof system has the same kind of B-verifiable fixed-axiom model and finite-depth soundness construction as ordinary Q or the flat CADJ calculus.

Then every emitted formula has logical depth O(log(t+2)). If B proved ordinary Q refutability implies an accepting flat run, Parikh bounding would give t <= poly(|p|) from a supplied ordinary refutation p. After the self-refutation comparison, this would imply a refutation with polynomially many rows and logarithmic depth in self-proof length. The same finite-depth contradiction applies.

In particular, a fixed collection of unary increment/decrement registers has numeric values bounded linearly in source time. Merely changing Cantor codes to flat syntax while leaving such a representation and extraction architecture intact does not repair B completeness. Explicit strings, binary storage, or a materially different extraction architecture are needed to escape this particular argument. They are not sufficient by themselves: deterministic blank-search coverage remains separate.

## Pointwise terminal-skeleton claim

I checked skeleton.erase and horn_translate.compile_rows. erase retains every rule and every premise pointer. compile_rows deliberately disables memoization for theorem rows, including repeated K and MP uses.

The proposed padding construction can therefore preserve a chosen sequence of premise-pointer bits in terminal refutation skeletons. Guard-weaken a supplied refutation to a proof of A -> False for a fixed closed Q theorem A, so it has no earlier literal False. Add an all-live K/MP chain rederiving A using either of two fixed earlier Q theorem rows, then apply the implication to reach the first literal False. Different pointer words give different erased skeletons.

For the actual fuel-blind deterministic transducer, nonzero outputs for a fixed descriptor agree across all fuels. Through a phase with T descriptors there are at most T such words. A family of T+1 padded refutations, of polynomial total size for fixed polynomial T in input proof length, therefore contains a skeleton omitted by that phase. B can formalize this bounded comparison.

This supports rejection of a universal same-witness coverage theorem. It does not reject the existential claim that some other skeleton yields a refutation within the phase. In particular it does not defeat formula-bank saturation merely by counting the many redundant proof histories.

## Remaining constructive obligations

No new machine table is supplied by this review. The flat-syntax compiler, its feasible ordinary-Q comparison, a binary or explicit-string implementation, deterministic blank-search coverage, and the 218-state allocation still require construction and verification. No statement here justifies marking the whole goal complete or blocked.

## Explicit extraction bounds and reviewed hashes

For the supplied history put N=|D|+2 and s<=t+1<=N. The number of primitive proof rows is n<=1+10(s+1). Let g(x)=16(x+1)^2. Every native primitive constructor I,Q,R,E on arguments at most x is at most g(x), and the exact nine heads and original TEM gate have constructor depth less than32. Raw command operands and proof references fit100(N+1). Thus every stored field is bounded by the fixed polynomial M(N)=g^[32](100(N+1)).

The packed proof satisfies w<=4+n+M(N), and |X|<=(4+n+M(N))*(4+12n)+1. These are explicit polynomial bit capacities paid by a fixed smash term in D. The polynomial Q(N) for complete macro simulation is separate; it dominates the fixed4702-fold cubic macro bound and the cubic fetch bound. It is not iterated with the number of commands because each actual successful source endpoint reestablishes the bound4+s on source values.

Operational AX annotation computes at most10 new Cantor pairs, bounded by g^[10](M(N)). Exact returned-stack equality then restores the bound by the actual returned source stack value. The rest of the suffix array is reused. This is not a variable-length HFS/Cantor proof-history construction.

Independently rechecked SHA256 values:
- Original machine: d147363c8afd6bcc352777c1ed3a76bfc2f02826120215e9a3c4d5311164302b
- Reviewed REPORT.md: e5c2890d631c3a9913df9a70af00ef72d92b9360c910ee357b506d2732d265ba
- Reviewed FLAT-EXTRACTION.md: 4a7e487b6d8dbd6a26a112392e1ce398206f2b7bbd6bbb8e8762a51b38230708
- FINITE-DEPTH.md: b83a4bd59f81b27e4ad8dab9c19bf02112fd9a3b57b3a1cebcbbb572bd4da80f
- Native expander: 10f88a629dcb3eaa9205cccb7f6af4da765cb2c10be4b16e26fbc6e824f17e44
- Source command proof: 8255dbadd481c8bafc21ccc3682b5d0e5eadea59d21c871422de7c4c2a22d7e2


