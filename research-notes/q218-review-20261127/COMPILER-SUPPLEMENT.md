# Further compiler ingredient reviews

27 November 2026. These are supplements to the seven-file review snapshot. They do not certify a full compiler, blank search, or a machine state count.

## Saved finite-library guards

I read and parsed the exact archive files under C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/k-schema/viable-alternative/:

- native-neighborhood-probe-change-certificate.json: 7,694 expression nodes and 97 templates.
- native-universal-instance-certificate.json: 5,903 expression nodes and 94 templates, including universalSeriality and universalSelfInstanceFromVacuity.

An independent structural check of the 97-template certificate instantiated callee parameters, followed the saved I-child paths, and compared caller guards literally. It found 22 order obligations: 15 child-path proofs and seven exact caller-guard reuses, with zero failures. All 62 instantiated CALL disequalities were exact unordered reuses of the caller's stated disequalities. The sole primitive GATE_Q218 row is in oldGateFromQ218 and has exactly its two explicit caller disequalities.

Consequently these saved guards transfer under any raw constructors with I(a,b)>=a,b and unchanged raw-child equations. The equality case I(0,0)=0 is allowed. No Cantor-specific polynomial identity, strict inequality, residue argument, or monotonicity is needed for these particular guard proofs. The two additional universal templates expose no guards, contain no R8 or gate row, and call guard-free templates or the preceding universalSeriality theorem.

This accepts the guard-transfer component of the proposed combined library. Exact merging/rebasing, AX/MP/GEN endpoint checking and the whole compiler remain separate. The extra universal templates came from a legacy certificate, so its old gate is not imported as a new primitive; only the two stated gate-free additions are used.

The repaired raw pair is also strictly monotone in each operand. Off (0,0), write P(a,b)=(H(k)*2^k+a)*2^l+b, where k=|a|, l=|b| and H(k)=2^(2|k+1|-1)+k+1. The factors are nondecreasing and the explicit operand contribution is strictly increasing. P(0,0)=0 is below every other value. This extra fact may help other templates, but was not needed for the 22 guards just checked.

## Capture-safe UI without a mutual recursion

Let d be the exact capture-safe substitution S(c,x,y). Normalize c to c* at a base above every label of c,d,x,y, so all binders of c* avoid x and y. The substitution e=c*[y/x] is then literally free-for. Apply QMap_x to the closed alpha implication c->c*, and apply the newly constructed legal UI to obtain Q_x c->e.

The terms e and d have the same original binding incidence and the same replacement of free x occurrences. Normalize both at a second common base above all their labels and compose the resulting closed alpha implications to obtain e->d. This includes x=y and occurrences shadowed by an x binder. There is no eigenvariable problem in QMap because its premise is an assumption-free theorem.

Three Norm calls and one legal UI preserve O(N^2) structural work for N input nodes under the reviewed helper hierarchy. Bit bounds must additionally use the bound on fresh-label lengths. This construction depends on the exact capture-safe substitution and normalizer incidence lemmas; it is not a replacement of a literal UI target by an unproved alpha-equivalence rule.

## Caching the functional helpers

I read the exact source C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/integration/pra-proof-translation-technique-review/ordinary-q-functional-compiler/pra-ordinary-q-functional-compiler-v2.txt. Its section 1 proves free support and fixes the whole-proof reserve W. Section 5 exports closed helper implications after discharging temporary assumptions. Section 7 explicitly recurses on original u in TS and original B in FS.

This supports compiling each helper once at canonical output tuples and universally closing those output coordinates. The varying pairs are z,w for Value; r,s,z for VI; r,s for FI; r,z for TS; and r for FS. Each pair has two coordinates, still a fixed number per contract. Parameter a and the original X_i coordinates stay fixed in W. Child witnesses and reserve-dependent locals are bound in the exported contracts.

Before a cached theorem is instantiated, alpha-freshen both its local binders and its universal output prefix away from all actual output coordinates. Successive legal UI then realizes simultaneous substitution. A reserve bridge changes only bound names. Any newly discovered free varying reserve coordinate would have to be quantified too or included in the cache key; the cited support clauses rule this out for these five contracts.

A conservative syntax forest contains every one-step u[t/x] from original subterms and source labels, plus all their subtrees. There are at most O(n^3) original triples and O(n^2) nodes per substituted tree, hence O(n^5) occurrences. TS and FS do not feed their substituted output back as a new structural recursion input. Value and the other lower phases can use the resulting polynomial forest. This controls context variation in a way that plain sharing of output proof rows does not.

This is a sound caching design, not yet an implemented scheduler proof. In particular source section 3 uses a truth-table printer with a 2^m loop; growing-context uses still need replacement by explicit conjunction projections/reassembly and fixed Boolean templates. The historical section 7 majorant is explicitly only primitive recursive. Finite suppliers, their exact guards, the bounded scheduler, the full ordinary consistency bridge, and physical blank-search coverage remain obligations.

## Exact finite-library input hashes

SHA256 values independently read from the archive files:

- native-neighborhood-probe-change-certificate.json: 65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c
- native-universal-instance-certificate.json: 60c661f57b84b289be289f932c9fb5e048a7fbf60d1f2eb447767b028f569c03