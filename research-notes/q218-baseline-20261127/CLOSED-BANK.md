# A proof-bank interface for a polynomial compiler

27 November 2026. The deduction lemma here is elementary and unconditional.
Its application to the complete historical Q compiler is still an audit task.
It does not prove polynomial blank-search coverage.

## Local deduction without copying closed proofs

Maintain a global sequence of previously established assumption-free proofs.
A local block has its own finite assumption list and can cite the endpoint of
any earlier global theorem. A cited theorem may contain free object variables;
it is still closed in the relevant sense, since it has no open hypotheses.

To discharge a local assumption H, process only the local block. For a global
theorem P, cite the existing endpoint P, introduce the fixed K instance
P -> (H -> P), and apply MP. Do not copy the derivation of P. For a local MP,
use the fixed S instance on the two already transformed local endpoints.
For H itself use the fixed proof of H -> H. Other retained local assumptions
are weakened by K and MP.

At GEN_x the deduction step is allowed only when x is not free in H or in
any retained open assumption. Generalize the transformed H -> P, then use
distribution and the paid vacuity H -> forall x H to obtain H -> forall x P.
When the target basis does not have general vacuity as a primitive schema,
its proof must be supplied as an actual assumption-free theorem. The count
of open assumptions alone does not discharge this side condition.

For a fixed number k of local assumptions, this uses a constant-factor
increase in local row count, plus the sizes of any supplied vacuity templates.
It has no multiplicative factor in the length of a cited closed derivation.
Reference indices grow only logarithmically in the global row count.

## Why the historical implementation needs rebuilding

The historical PRA compiler uses actual Join operations that copy both input
packets at every MPpack and combines recursively produced packets. Its Unpack
also searches a numerical six-dimensional box. Those are legitimate PR
definitions but are not automatically feasible after changing formula coding.

A feasible implementation should instead use a flat row array and selected
endpoint indices throughout, retaining the exact primitive AX/MP/GEN equations.
It can append each closed child lemma once, cite it from a parent local block,
and pack the final row array once. A new self-delimited header must expose
width, row count and selected root directly; the old bounded search over all
possible headers is not the desired implementation.

The source functional compiler also invokes a truth-table proof generator.
When a growing domain guard has N conjuncts, a generic truth table is an
exponential procedure. Projection and reassembly of that guard should instead
use N applications of fixed conjunction templates. Every other propositional
call must be identified as a fixed schema with substituted opaque arguments,
or receive its own polynomial construction. It cannot be declared constant
because its printed source uses a short helper name.

## A remaining dependency to audit

The source Value/VI/FI/TS/FS/UI procedures have a fixed hierarchy of structural
phases. A polynomial reconstruction can compute the finite bundle of needed
closed child lemmas once per subproblem and reuse it. Universal closure of
fresh helper parameters can support instantiation at different requested
labels, but the actual instantiation proofs and eigenvariable conditions must
be paid. Counting strict-child recursion alone does not exclude repeated
duplication of whole child derivations.

AlphaEqR and UISchema must receive the same review. Their substitution and
alpha-normalization preserve constructor shape, which gives polynomial syntax
work. That observation does not yet give polynomial proof output. Each helper
must expose a recurrence for the new global-bank row count, and its fresh-label
rules must preserve polynomial bit lengths. All source reserves and guards
remain in force.

The relevant retained sources are under
C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/integration/pra-proof-translation-technique-review/:

- ordinary-q-functional-compiler/pra-ordinary-q-functional-compiler-v2.txt
- ui-normal-form-consumer/pra-ui-normal-form-consumer-v2.txt
- ui-normal-form-consumer/pra-positive-alpha-comparison-corollary-v2.txt
- relational-row-compiler/pra-intermediate-relational-row-compiler.txt

These sources are read-only. This note proposes a new implementation and a
cost audit; it does not relabel their PRA theorem as a theorem of B.
