# A ground unary-function calculus for full PA

Each raw numeral denotes a unary numerical function of one environment e. This is a formula-by-formula interpretation into PA. The object theory quantifies only over numbers. Function descriptors of arbitrary unbounded syntax are never passed as values to an evaluation function in PA.

## Coding

Let Cn denote Cantor pairing, with total PA-definable inverse functions. Code I(a,b)=4Cn(a,b) represents pointwise material implication, with nonzero values designated true and output in {0,1}. The code zero, numerically I(0,0), is the constant one function; this makes its exceptional equation valid. Write C(f,g)=4Cn(f,g)+2 for composition f after g. This is exactly the old machine's generalization U(g,f), so its theorem-level rule has the sound meaning of substituting an arbitrary numeric function into a theorem true for every environment. J(f,g)=4Cn(f,g)+3 denotes the pointwise pair e↦Cn(f(e),g(e)).

The remaining residue encodes L(x,y)=4Cn(x,y)+1. Define d(P)=L(P,0). For fixed e, let m be the least n such that P(Cn(n,e))=0, if such an n exists. The value d(P)(e) is m−1 when m>0 and zero otherwise. In particular the old numeric target 1=d(0) is the constant zero function, denoted F. Define G(f,g)=L(J(f,g),1). This yields the constant zero-or-one function for the statement ∀e f(e)=g(e). This differs from ordinary arithmetic equality at a supplied environment. The remaining eight designated numerals 9,17,21,29,33,37,49,53 denote numeric equality on a paired input, identity, successor, addition on paired inputs, multiplication on paired inputs, first projection, second projection, and Boolean implication on a paired input respectively. None collides with d or G. All unassigned residue-one numerals denote constant zero. Constructors have smaller children except at the separate zero case.

In the original codebook, decoding the first fourteen residue-one codes gives the following table. Pairs are ordered x,y in L(x,y).

| Code | Pair | Role |
|---:|---|---|
| 1 | (0,0) | d(0), constantly zero because syntax 0 is constantly one |
| 5 | (1,0) | d(1) |
| 9 | (0,1) | numeric equality |
| 13 | (2,0) | d(2) |
| 17 | (1,1) | id |
| 21 | (0,2) | successor |
| 25 | (3,0) | d(3) |
| 29 | (2,1) | addition |
| 33 | (1,2) | multiplication |
| 37 | (0,3) | first projection |
| 41 | (4,0) | d(4) |
| 45 | (3,1) | G(0,0), since J(0,0)=3 |
| 49 | (2,2) | second projection |
| 53 | (1,3) | Boolean implication |

Write E(a,b)=C(eq,J(a,b)) for ordinary pointwise equality and [P;t]=C(P,J(t,id)) for evaluation after extending the environment with t(e). Let sigma(h)=J(fst,C(h,snd)). The exact 25 emitted rows, occurrence codes and their order are frozen in cartesian.json. Five congruence rows concern *global* G, including G(a,b)→G(d(a),d(b)). Pointwise equality at one input would give an invalid version of the latter rule. Implication needs no two separate congruences: its normalization identifies I(a,b) globally with C(impl,J(a,b)), to which ordinary composition and pairing congruences apply.

## Forward finite proof constructors

Global reflexivity follows from G(C(id,a),a) twice through the Euclidean row. The same row gives symmetry and transitivity. G(a,b) then permits replacement under either argument of C or J, under d, and under I by its normalization. G and the transport row give both pointwise implications between globally equal terms. Proofs of all algebraic rewrites below are finite compositions of these fixed templates.

Take an arbitrary assignment rho of raw unary terms to the free arithmetic variables of an ordinary PA derivation. Translate variables by rho, zero by F, successor by C(succ,t), addition and multiplication by composing the appropriate fixed unary operation with the pair of arguments, equality by E, and implication by I. Falsity is F. For ∀x Phi, extend the environment assignment to rho+(x)=fst and rho+(y)=C(rho(y),snd) for y distinct from x. Form P=T(Phi,rho+) and translate the quantifier as

    A(P) = [P;F] ∧ [P;C(succ,d(P))].

Conjunction is the classical abbreviation (U→(V→F))→F. This represents ∀n P(Cn(n,e))≠0 at e by the least-counterexample argument. The proof compiler never decides whether a particular counterexample exists.

The substitution lemma has two parts. First, moving C(−,h) through a translation gives a finite G proof of

    C(T(Phi,rho),h) = T(Phi, y ↦ C(rho(y),h)).

Keep both a version for numeric terms and a version for formulas. Ordinary constructors use associativity, distribution over J, zero composition, or the implication normalization. For the quantifier case one needs G(C(A(P),h),A(C(P,sigma(h)))). For either conjunct, associate compositions and distribute J. The first projection of J(v,id) is v and the second is id, so

    C(sigma(h),J(v,id)) = J(v,h).

For the base v=F use zero composition. For the successor conjunct use C(d(P),h)=d(C(P,sigma(h))) and associativity with successor. This yields the displayed naturality of A. Applying the formula induction hypothesis to P at sigma(h), the assignment on its body has bound-variable image C(fst,sigma(h))=fst and parameter images C(C(rho(y),snd),sigma(h))=C(C(rho(y),h),snd). Derivation under extensionally equal assignments is itself a structural induction, using precisely the G congruences above. Width and nesting of the parameter tuple are unrestricted.

Second, taking h=J(t,id) on the open quantified body gives G([P;t],T(Phi,rho[x:=t])). Here C(fst,J(t,id))=t, and C(C(rho(y),snd),J(t,id))=rho(y). For ordinary free-for substitution Phi[s/x], a separate syntax induction gives G(T(Phi[s/x],rho),T(Phi,rho[x:=T(s,rho)])). Under a binder y choose y fresh for s. Naturality of the numeric term s at snd identifies the lifted occurrence of the replacement. Genuine shadowing of x overwrites its assignment. These lemmas allow UI and equality substitution to target the actual formula tree occurring in the supplied ordinary proof.

The retained rho8 gives K, S and Peirce by the existing dominated-implication derivations, using the identical I coding. The added F→a supplies explosion. Thus ordinary two-valued propositional templates, including conjunction introduction/projection, are derivable. The descent row is

    [P;F] → (([P;dP] → [P;succ(dP)]) → [P;x]).

At x=dP, Peirce gives [P;F]→[P;dP]. For arbitrary x, weakening [P;succ(dP)] gives [P;F]→([P;succ(dP)]→[P;x]). This gives UI from A(P). For GEN compile the preceding proof twice, with x mapped first to F and then to C(succ,dP); use the two substitution lemmas and global transport to form A(P). The full induction proof instantiates the *actual* translated step predicate at dP, obtains [P;dP]→[P;succ(dP)], and uses [P;F] to complete A(P). Ordinary quantified distribution follows by UI at the two required instances and conjunction introduction. A vacuous generalization follows in the same way when its antecedent is independent of the bound variable. Pointwise equality substitution is a primitive schema using exactly [P;a] and [P;b]. Reflexivity follows by using add(a,F)=a twice with the predicate on an extended environment given by E(fst,C(a,snd)). The six remaining Peano/recursion axioms are literal rows.

For a code bound, structural translation enlarges the syntax by a fixed template per constructor plus copies induced by A and environment lifting. For example take an input size bound N on all present expression and assignment trees and bound one syntactic layer by a sufficiently large fixed polynomial in N+2; alternatively take the primitive-recursive maximum over all syntax of size ≤N for that finite local operation. Iterating through the supplied formula depth gives a primitive-recursive bound, including all fresh labels. In the proof compiler, the earlier-premise call tree has branching at most two and depth at most the length of the given ordinary derivation. Iterate the monotone local bound on assignment growth down the tree, then the assembly bound back up. The accumulated finite derivations are verifiable by PA induction. Choosing the closed-theory Hilbert presentation avoids generalization over local undischarged assumptions.

## Reverse finite proof constructors

For each supplied raw code c form an ordinary formula graph V_c(e,t) by course-of-values recursion on c. The finitely many base functions have fixed graphs. Pair and composition join graphs with fresh existentially bound intermediate values. Implication has a graph giving either zero or one by excluded middle applied to the two supplied values. A G graph returns one just if every pair of values given by its two subgraphs at the same environment is equal; it returns zero otherwise. For d, substitute the graph for P in the least-counterexample definition above. The least-number principle in ordinary PA, together with the assumed totality and functionality of the previously built subgraph, gives a finite PA proof of existence and uniqueness for d's graph. For G use classical excluded middle for its particular first-order sentence. Each subgraph is of smaller syntax rank. Its occurrences in these finitely many graph templates are bounded by a fixed constant. Hence an expansion and corresponding proof constructor are bounded by a primitive-recursive function of the finite input code (an exponential bound in the numeric code suffices for the raw graph-size recurrence up to fresh-variable encoding). This constructs, for each c, a PA proof of its particular totality/uniqueness formula. It does not yield a PA formula uniformly evaluating satisfaction for all codes c.

Translate a proved raw c to the ordinary theorem ∀e∀v(V_c(e,v)→v≠0). All cartesian identities and their G-congruences have fixed graph proofs; for d use equality of the counterexample predicates at every numeric argument and uniqueness of the least counterexample/default. The naturality row uses identical fibers P(Cn(n,h(e))) on the two sides, so their selected values coincide. The Peano and numerical rows follow from their ordinary PA proofs, and the single descent row follows by the least failing positive n when P(Cn(0,e)) is nonzero. Constructor instantiation, substitution and conservative graph elimination all operate on explicit finite syntax. MP preserves the translated theorem. Right composition of a proved term with arbitrary d preserves it using the proof of that specific term's totality. Numeric code one denotes zero everywhere; instantiate the resulting universal theorem at zero with its fixed value to obtain an ordinary PA contradiction.

## Price and scope

With the PA196 emitter macros, 40 bounded layouts gave a complete 25-row emitter of 9,150 instructions and 266 distinct source nodes. The whole source has 9,826 instructions and 336 nodes. The old six-head block is replaced by all 25 rows, and the guarded-gate value by old truth 0. The old selector generalization is now semantically useful right-composition rather than a discarded opaque atom. Because an arbitrary emitted direct G or E theorem might share a small code, a complete command-word proof must check the minimum codes used by the constructor rows, the generalized selector offsets, and arbitrary-cache normalization before a literal calibration. The maximum source path is 86, outside the original framing budget. This experiment has no new qualifying literal table.

The revised axis code keeps G(f,g)=4Cn(f,g)+3, uses J(f,g)=4Cn(f,g+3)+1, and d(p)=4Cn(p+1,2)+1. Numeric goal 1 is now an independently reserved F=0 function. In residue one the three classes are disjoint: pair has second coordinate at least 3, d has second coordinate 2 and first at least 1, and constants use the remaining slices. The selected eight constants are 5,9,13,17,21,25,29,41. Cantor injectivity and the coordinate inequalities prove disjointness uniformly. This leaves the twenty-five mathematical schemas and both translations unchanged. Among 128 trial layouts the best whole source has 8,459 instructions and 328 distinct nodes. The alternative finite tagged application algebra reduced the row count to 22 but its whole register program increased to 11,787 instructions and 356 nodes. No physical reduction follows from these source counts.
