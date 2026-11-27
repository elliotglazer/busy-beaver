# Independent unpaid-quantifier and modal-phase review

27 November 2026. Additive conventional paper and finite implementation review. Earlier manifests remain unchanged.

## Reviewed components

The source pin set is in MODAL-UNPAID-SNAPSHOT.json. Main pins are:

- modal_phase.py: 64a0e1239b8823f66ac54ed01ce93b1e2f807578888c0b3c282cc76089151450.
- MODAL-FRAME-COVERAGE.md: c2095473c72c0fc3e3eda6538cb6f2ae566c6e214fb9414fadf27e369978b3fe.
- unpaid_universals.py: 1ad4f7ab158a656a62e6e1c9ce31abc2f3d9c6d9747049603caae07f72b23144.
- horn_backdoor.py: 2a755e5e1959ee360b06acc1fd514395fb8cf3f82e816d0f99b9f66a4c78ed02.

Both arguments require a canonical acyclic dictionary and paid formula nodes containing False, closed under implication children and universal bodies. An opaque universal with an unpaid body does not meet this interface.

## Default-true unpaid universals

The argument in UNPAID-GEN-AND-V.md is sound under its stated remaining coverage assumptions. Use one final satisfying assignment and a final countermodel for each paid GEN body whose conclusion is not an established unit. All models satisfy the final clause bank. A stale model from an earlier pass is insufficient.

Extend valuations pointwise to arbitrary ordinary proof syntax, keeping paid atom/box values, setting unpaid universal formulas true, and setting unpaid equalities false. Paid gate definitions and formula-child closure give agreement for represented formulas. At an unpaid GEN conclusion truth is immediate. At a paid conclusion, an absent unit would supply its own countermodel falsifying the already proved premise. Thus the proof-row induction works across the whole finite family.

For an actual V axiom A->Q_x A, an unpaid right-hand universal is true. A paid one has its actual absence-guarded V clause. This pays arbitrary V rows without acquiring their shells from the supplied proof. Fixed theory heads are either genuinely supplied or closed unpaid universals.

UI and mixed QK do not become valid merely by defaulting their missing boxes to true. For example (forall x False)->False is a legal UI instance that then evaluates false. The source explicitly preserves these coverage obligations. It also correctly requires reassessing Boolean width/backdoor after closing universal bodies.

## Modal frame construction

The separate modal phase pays every QK and GEN row by a genuine finite-frame semantics. It has a different remaining boundary: arbitrary V and UI still need genuine coverage.

For a binder x, enumerate every subset I of its paid boxes and each other paid target Q_x B. If the current proved Boolean clause bank and the bodies of I entail B, the conditional proof printer establishes the actual implication chain of those bodies to B. It discharges its temporary Not B and body hypotheses before GEN. GEN x, original QK and MP then prove the corresponding boxed implication. Its final clause has one positive literal, so the initial positive-literal cover remains sufficient.

The intermediate quantified implication chains are proof nodes, not additional paid premises. This distinction is explicit in the source. There are at most K*2^k possible clauses when k bounds paid boxes for any one label. Conditioning and lifting have at most k single-assumption discharges. The conservative proof bound is poly(K,|D|)*c^(b+k), including local proof expansion. Earlier whole packets are referenced, not repeatedly copied. Repeated passes remain within that bound after changing fixed polynomial factors and exponential constants. Logarithmic b and k therefore give polynomial phase and literal-history bounds.

At a consistent stationary point, the code collects one model of the final bank and a model of S+bodies(I)+Not B for every absent modal clause. Every resulting world satisfies S. For any world v, its true paid x-boxes form one of the already enumerated subsets I_x(v). If a target box is false at v, its modal clause cannot be in S. Therefore the precomputed witness exists, even when v was itself newly added to the family. This avoids a hidden infinite closure of new world types.

Connect v to those witnesses. All successors satisfy every true paid box body, and some successor falsifies each false paid box body. Empty successor sets correctly make all boxes true. Structural induction on the acyclic formula graph then identifies every paid gate value with actual modal evaluation. This includes nested paid universals because their bodies are paid.

Arbitrary missing universals use the same accessibility relation, not a true constant. Pointwise propositional logic, QK and global GEN are valid. Finite proof-row induction excludes a covered refutation in a nonempty stationary frame. The induction can use explicit polynomial arrays over worlds and supplied proof syntax; it does not require a first-order truth predicate.

## Nonparallel coverage boundaries

The default-true phase removes external GEN and V acquisition, but needs genuine UI and mixed-QK coverage.

The modal phase removes external GEN and QK acquisition, but needs genuine UI and V coverage. The former automatic V argument does not carry over. An x-edge can change an x-free atomic formula's value, so A->Q_x A can fail in an arbitrary finite modal frame. The source explicitly acknowledges this.

Neither phase asserts that its auxiliary valuations or frames are arithmetic structures. Each successful positive run instead prints actual original Horn proof rows, with the separate accepted ordinary-Q DAG simulation as its final proof interface.

## Independent execution

check_modal_independent.py independently closed48 small clause systems by full Boolean truth tables. Of these,42 had stationary models and6 became inconsistent. It checked116 resulting worlds, all paid box values, and3150 arbitrary QK instances, including foreign boxes and labels. It also checked generalization on formulas true at every world.

A separately constructed quantified equality-symmetry consequence produced9192 original ground rows and passed the original proof checker. This exercises actual conditional discharge followed by GEN/QK, rather than only evaluating an abstract model.

Three malformed or closure-incomplete inputs were rejected. Four genuine default-true EF/GEN/V rows held. Explicit uncovered UI and modal V examples failed as required. The receipt modal-independent.json records hashes, counts and limits.

## Status

Accepted as conditional source-level coverage results and tested finite implementations. No theorem yet gives a suitable polynomial unary dictionary satisfying all remaining UI/other-axiom coverage and resource caps for every ordinary Q refutation. No replacement machine table, state count or complete B-internal blank-search theorem follows.
