# Conventional PA-internal reverse implication

Target: for the unchanged literal PA196 machine and its ordinary arithmetic finite-trace sentence H, establish `PA |- H -> not Con(PA)`. This is a conventional proof, pending root review, not a new kernel theorem. It uses the published exact machine/source simulation as a checked reference and supplies a syntactic replacement for the external HF-truth argument. No consistency or soundness of PA is a premise of the target theorem.

## 1. Formula and derivation translation

Translate machine equality `E(a,b)` to `x_a=x_b`, membership `M(a,b)` to `Bit(x_b,x_a)`, implication to implication, and universal quantification to universal quantification of the same named variable. Machine code zero is truth. The exceptional implication code zero is translated consistently as truth. Code one translates to `Bit(x_0,x_0)`, whose negation PA proves.

Call this finite syntax function tr. The recursive numeric decoder always reduces its code, so tr is primitive recursive by course-of-values recursion. Fresh auxiliary variables are chosen above the largest index in the finitely supplied formula. This is a syntax operation, not a satisfaction predicate.

The six logical heads translate to first-order logical validities with equality, with fixed proof templates and computable instantiations. The restricted rho8 is a propositional tautology even without its numerical restriction. Modus ponens and generalization translate directly. It remains to provide a uniform PA-proof constructor for each permitted gate instance.

## 2. Uniform finite comprehension in PA

For each arithmetic formula psi(x,p), PA proves

`forall n, exists s < 2^n, forall x<n, (Bit(x,s) iff psi(x,p))`.

The proof is by the PA induction instance with induction variable n and formula displayed above. At zero use s=0. At the successor, take the previous witness s and split by excluded middle on psi(n,p). Use s in the false case and s+2^n in the true case. Elementary binary-digit identities prove preservation of the lower bits and the required new highest bit. Exponentiation and Bit may first be handled in a fixed conservative definitional extension of ordinary PA and eliminated by their fixed PA proofs of totality and definitions.

This describes a primitive-recursive proof generator indexed by the finite syntax code of psi. It inserts that formula into one fixed induction template, makes a fixed number of substitutions and fresh-variable renamings, and invokes fixed arithmetic proofs. It does not calculate which psi(n,p) are true. Thus an unbounded formula psi creates no truth-computation or reflection premise.

Take n=a+b+1 and psi(x,p) equal to `(x=b or Bit(x,a)) and phi(x,p)`. PA proves that x=b or Bit(x,a) implies x<n. The constructed s therefore satisfies, for all x,

`Bit(x,s) iff (x=b or Bit(x,a)) and phi(x,p)`.

This gives exactly the pointed finite-separation witness used by the PA196 gate. The extra equality- and membership-vacuity conjuncts are logical theorems when the gate's guard c!=a,b holds. The numeric decoder's self-freshness, namely that formula c contains no free variable x_c, is proved by structural/course-of-values induction on c. When the guard fails, the emitter returns truth. Consequently each emitted gate has an ordinary PA proof built uniformly from a,b,c.

The a=b case uses PA's theorem `not Bit(x,x)` just as the source-level HF proof uses irreflexivity; it does not require set extensionality or a stronger set theory.

## 3. Finite proof extraction from the command interpreter

The supplied `PA196/Logic/CommandSoundness.lean` defines the exact invariant: the top and cached formula have derivations, and the encoded stack is a stack of derivable formulas with a proved zero tail. For this argument replace the Prop-valued existence assertions by explicit finite derivation codes. Initial truth has the fixed identity derivation.

- An ax command appends the exact six head proofs, the restricted rho8 proof, a generalization of the cached proof, the saved top proof, and the gate proof. The rule constructors are exactly those in the source.
- A successful mp command appends the modus-ponens constructor to the two supplied derivations. A failed match resets the same values to truth and keeps its fixed proof.
- Stack pop and movement retain the annotations, with zero underflow returning the fixed truth proof.
- The shift halt test is `t+h=1`. PA proves this implies t=1 or h=1. Therefore a successful halt yields one of the stored derivations of code one. We do not use `not_refutable` to rule out this branch.

The map from a finite command execution to these annotations is primitive recursive. Using proof DAGs with references to earlier nodes gives a particularly direct implementation, although explicit proof trees also have a primitive-recursive size bound. Every branch either returns an annotated successor store or a concrete refutation. PA verifies this invariant by induction on the supplied execution length.

Applying the tr proof compiler to the resulting derivation of code one, then appending PA's fixed proof of `not Bit(x_0,x_0)`, constructs an ordinary PA proof of falsity.

## 4. From a literal halting trace to the command execution

Use the exact published blank-startup frame and the published primitive source-to-literal block invariants. These invariants concern finite words, register arithmetic and finite transition paths. Their verification needs arithmetic induction on scan lengths and the supplied trace; no semantic truth assertion occurs here.

For a supplied literal halting trace of length t, reconstruct source boundaries up to the first halt. Each completed source instruction takes a positive number of literal steps, so at most t source instructions are required. Initial startup is a fixed finite prefix. The only undefined transition is the designated halt; all register scan/decoder paths terminate at the stated next boundary unless that halt is taken. A halt cannot occur unnoticed inside a nonhalting primitive block, by its exact row invariant.

The reconstruction and expansion functions are primitive recursive, bounded by the supplied trace length and its finite contents. Canonical source configurations along that trace determine the command boundaries and command operands. A partial final command can only halt through the unique goal-test branch, which has already supplied the code-one proof annotation. The exact blank trace and zero-register conventions fix the initial annotation rather than adding a hypothesis about it.

The compiler can be made total on arbitrary alleged traces by returning a fixed default on invalid traces. PA proves that the valid-trace premise selects the successful branch. Formula values and proof codes may grow rapidly, but primitive-recursive totality is sufficient here; no elementary bound is being claimed.

## 5. Internal conclusion and scope

Composing the preceding finite algorithms gives a primitive-recursive function f with the syntactically verified property

`PA |- ValidHaltingTrace_PA196(t) -> Proof_PA(f(t), falsity)`.

Existential quantification gives `PA |- H -> not Con(PA)`. Together with the published PA-internal ordinary-refutation-to-literal-halting bridge, this yields the intended biconditional for the unchanged baseline at the conventional mathematical level.

The exact numeric representation of ordinary proofs is not changed. If fixed definitional extensions or DAG proofs are used as conveniences above, their primitive-recursive eliminators must be composed into f; PA proves their correctness. The existing `InternalConsistency.lean` only states one direction of its particular proof-predicate transport, so it should not be cited alone as a new formal biconditional.

This proof does not assert PA's consistency. It proves that a supposed halting trace can be converted into a supposed contradiction proof. The new predicate-calculus proposal still needs its own two translators; this baseline argument does not automatically validate it.

Root should review the exact physical segmentation inputs before marking the whole ordinary arithmetic statement accepted. No new Lean elaboration or independent kernel certificate is included.
