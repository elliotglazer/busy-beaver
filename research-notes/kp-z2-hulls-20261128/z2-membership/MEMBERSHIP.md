# Pure membership alternative: a pair-closed bound and full Separation

For a Theory-K-style first-order frontend already built for equality and membership, this is my recommended schema. It uses **one nonlogical binary relation, no constants, no functions, and one formula hole.** The first and third rows together are equivalent to full unique Separation; spelling out extensionality once avoids duplicating a formula with parameters inside a uniqueness clause. Write P(u;x,y) for ∀t(t∈u↔(t=x∨t=y)), with this formula inlined.

    Ext.     ∀x,y [(∀z(z∈x↔z∈y)) → x=y].
    Bound.   ∃c [(∃x,y∈c x≠y) ∧ (∀x,y∈c ∃u∈c P(u;x,y))].
    Sep.     ∀b ∃s ∀x [x∈s ↔ (x∈b ∧ φ(x))].

The parameters of φ may be arbitrary objects and its quantifiers are unrestricted. The bounding variable may occur as a parameter after ordinary capture-free instantiation. The output s is fresh and all remaining parameters are universally closed. Bound guarantees unordered pair closure **inside the same c**; a different pair-closed bound for every finite configuration would not implement this interpretation.

## Reciprocal ordinary proof transformations

Inside the relational theory choose one witness c for Bound. Interpret individuals as its members, predicates by arbitrary objects read extensionally on c, incidence by membership, and the Pair2 constructor by the Kuratowski operation ⟨x,y⟩={{x},{x,y}}. Three applications of pair closure build its graph witness in c. Ext gives uniqueness. Its injectivity requires no Foundation: the distinct members of a Kuratowski pair are its singleton and doubleton when x≠y; in the diagonal case the ordered pair has exactly one member. Equality therefore recovers both coordinates in the two cases. The two distinct seed individuals and unrestricted Separation over c prove the other Pair2 axioms. The interpretation's source predicate equality is agreement on c, which survives arbitrary set quantifiers. Eliminate c once at the end of a translated refutation. The arithmetic and induction construction is in SCHEMA.md.

In Z₂ use all sets of numbers as the single object sort, with extensional equality. Write Bit(n,i) for the usual decidable binary digit relation, and code an object X by n exactly when ∀i(i∈X↔Bit(n,i)). Define

    X ∈* Y  iff  ∃n [Code(X,n) ∧ n∈Y].

Every n has exactly one object with that code, by ordinary comprehension and uniqueness of binary bits. Each object has at most one code; infinite objects need have none. Therefore agreement of interpreted members is genuine extensional agreement of sets of numbers: to test a given n, use its bitset object. Take c to be the whole number set. Its members are precisely the coded objects. On any two such members with codes n,m, form the subset {n,m}, which has binary code 2^n if n=m and 2^n+2^m otherwise. This object belongs to c and has exactly the required interpreted members. The empty bitset and the bitset of 1 furnish two distinct members. All uses of exponentiation are ordinary arithmetic theorems of Z₂.

For arbitrary original bound B and object parameters, define the target witness S by the single ordinary comprehension n∈S iff n∈B and ∃X(Code(X,n)∧φ*(X)). Both directions of the incidence biconditional now follow from unique decoding of n. This is also valid when B is infinite, when parameters lack codes, and when φ quantifies over all objects. No collection of a sequence of second-sort witnesses is required. Together with the forward translation this is mutual relative interpretability with ordinary Z₂. PRA verifies both primitive-recursive proof transformations: coordinate/term graph elimination, arithmetic definitions of binary digits, ordinary capture-free quantifier substitution, and a fixed row-proof for each case. The assertion is at proof level, not merely equivalence between two model-existence statements.

## Measurements and a countermodel

The three fully expanded schemas occupy 17, 51 and 16 syntax nodes in the same four-bit format as Pair2. Including the three ENDs the ROM has 348 bits, padded to **44 bytes**, compared with 22 bytes for the two-sorted pair version and 57 for single application. This includes the operands of all binders. It encodes disjunction as (¬P)→Q. It excludes the common logical search, template allocation, formula substitution and runtime. These figures are measurements of these particular encodings; they are not a state-count or a minimality result.

Weakening Bound to “some nonempty pair-closed c” really does fail. Take two objects 0,1 with 0 empty and 1={1}. Ext and every Separation instance hold because there are representatives for every subset of each bound. Choose c=1: its unique possible pair is {1}=1. The weak theory thus has a two-object model in PRA; it cannot carry the proposed interpretation of unbounded arithmetic. sanity.py exhausts every subset of each bound in this example and independently tests the binary codes of 36 ordered pairs including their diagonal collision cases.

Compared with TSTI, this route never asks for a set of arbitrary object rows. Relative Separation builds subsets of the numeral codes found in a given row. A new power-set axiom for every arbitrary row, or unbounded comprehension over all objects, would destroy this reverse translation. Compared with PA, positive strength comes from arbitrary set quantifiers and parameters in Separation, which represent the full comprehension instances over c. Ordinary quantification over predicate objects is essential; the proof target uses no genuinely full standard semantics.

## Practical frontend target

The data files encode a compact mathematical frontend design. A real binary machine still needs an authenticated first-order proof enumerator with capture-free schema instantiation, global closure/freshness, exact equality rules, proof search completeness and a calibrated blank startup. A ground Horn machine or fixed-word arithmetic emitter does not gain those operations by loading 44 bytes. The local Theory K report documents how historical equality elimination and changes of schema affected literal state costs. These ROM measurements cannot be compared to K's literal state counts. No published checkout was modified.

### Shorter relational seed

For the preferred relational ROM replace “two distinct members of c” by “some x∈c satisfies x∉x.” Pair closure gives {x}∈c, and {x}≠x because x∈{x} while x∉x. This supplies the old seed with a fixed proof. Conversely the Z₂ interpretation uses the empty bitset as such a witness. No global Foundation or acyclicity assumption has been added. The additional three-row ROM membership_seed.rom includes this localized substitution, and its count appears in measurements.json. The two-object Quine countermodel fails precisely the new local condition.

The 41-byte seed form has row counts 17 + 45 + 16, giving 324 actual bits with stops. instantiate.py materializes closed Separation rows on a general pure-membership formula AST, including shadowing and arbitrary free parameters beyond the five template slots. Its checked sample binds the fresh output at 43 and retains the input as the literal matrix. This check exercises syntax, not a proof search or a Turing-table emulator. K214's actual command compiler recognizes six numerical heads, a dominated logical axiom, and guarded native gate codes, with MP and closed GEN. That is a different input contract from our general AST; an explicit numerical row generator, capture-free transport lemma and new calibration would be required before loading these templates into that runtime. [K214 command/calculus source contract](../busy-beaver-release/research-notes/k215-optimization/review/k214-command-compiler-source-proof.txt)
The [subsequent 1,366-state baseline](literal-build/README.md) instantiates the ordinary Z emitter, rather than changing the fixed K214 heads; its numerical bindings and quotient checks are archived separately.
