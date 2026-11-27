# Independent review of supplied-proof recoding

27 November 2026. This is a positive construction ingredient for the new flat native calculus. It does not establish ordinary-Q completeness of the entire new compiler or polynomial blank-machine coverage.

## An unguarded replacement for R8

The old R8 endpoint is

    ((c -> u) -> a) -> ((a -> c) -> (b -> c)).

Its old numerical guard u<=a is unnecessary for logical validity. From f=((c->u)->a) and g=(a->c), composition gives h=((c->u)->c). Peirce(c,u) gives h->c; K gives c->(b->c). Fixed composition and exchange then produce the displayed closed implication.

I independently replayed the exact supplied certificate against the composition, exchange, peirce and k endpoints in the pinned native-neighborhood-probe-change-certificate.json. The library SHA256 is 65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c. It uses 25 term DAG nodes and 13 proof rows: seven CALLs and six MPs. All endpoints match literally, all dependencies are earlier rows, and there are no numerical guards or disequalities.

The standalone checker also rejected a wrong final formula, a wrong minor premise, and a forward major reference. See check_r8_independent.py, R8-CERTIFICATE.json and R8-INDEPENDENT-REPLAY.json. These checks consume the already proved derived library endpoints. They do not replace the separate primitive-head audit of that library.

## Recode all raw operands

Write an old raw code as c=4*P_old(a,b)+r, where P_old is Cantor pairing. Define Phi(0)=0 and otherwise recurse into BOTH raw operands, including operands used as variable labels:

    Phi(c)=4*P_new(Phi(a),Phi(b))+r.

The new pair is the reviewed raw-child prefix code with P_new(0,0)=0. It never normalizes malformed operands before construction.

The zero alias is preserved. Phi is injective: a positive input cannot map to zero; equal positive outputs have equal tags and, by the new pair's injectivity, equal recursively decoded children. Induction down the old raw tree then gives equal inputs. Thus Phi commutes with I,Q,R,E, including their occurrences used to compute GATE binder labels, and preserves the GATE's literal disequalities.

Phi need not preserve the old numerical order guard. Replace each old R8 row by the unguarded derivation above. Other exact AX heads, MP and GEN transfer by the constructor equations and injectivity. Copy proof references through the emitted-root map. Metadata indices are not formula codes and are not transformed by Phi.

This transfers a supplied old native proof. It does not turn an ordinary refutation into an old P218 proof over B; that previously excluded step is not used.

## A polynomial size proof

Let n=bitlength(c). For a positive old child v, c>=2*v^2 gives bitlength(v)<=floor(n/2). If both old children are positive, c>=8*a*b gives

    n>=bitlength(a)+bitlength(b)+2.

With exactly one positive child, n>=bitlength(child)+2. Define v(0)=1 and v(c)=4*bitlength(c)-1 for c>0. Replacing a pending parent by its children decreases the total pending potential by at least one after charging the processed parent. The full raw tree therefore has at most max(1,4*n-1) nodes. This bound includes every label operand.

If x,y are the output children's bit lengths, a nonzero new pair followed by its two-bit tag has length

    x+y+2*bitlength(x+1)+2 <= 2*x+y+6.

By induction, each output child has at most 16 times the square of its old child's bit length. Hence for an old nonzero pair, where n>=3, the parent has at most 12*n^2+6<=16*n^2 bits. The raw inputs 0,1,2,3 are checked directly. Thus bitlength(Phi(c))<=16*n^2, including c=0.

The constants in this argument pass independent arithmetic review. In particular the c=0 tree still requires one node, so array bounds use n+1 rather than n alone.

## An explicit bounded scheduler

Use a breadth-first raw-node array. Raw zero is a leaf. For c>0 put z=floor(c/4) and invert Cantor pairing by binary search for

    T(lo)<=z<T(hi),  T(w)=w*(w+1)/2,

starting with lo=0, hi=z+1. At most bitlength(z+1) iterations find lo; set b=z-T(lo) and a=lo-b. Append the two children and their IDs. The invariant processed_count+sum(pending potentials)<=initial potential bounds all rows before append.

Child IDs exceed their parent IDs. A reverse-index pass can therefore compute each new code from already computed child codes. Raw values have at most n bits, IDs have O(log(n+2)) bits, and outputs have at most 16*n^2 bits. The explicit arrays and bounded arithmetic traces fit polynomially many bits. A fixed iterate of Omega1 supplies their capacity. No table through every numerical code below c, and no numerical scan up to c, is used.

A fixed native-library expansion multiplies row count by a fixed constant. Its substituted expression depth is fixed, so the raw pair's additive bit-length bound keeps each emitted formula polynomially sized. This gives a concrete feasible route for supplied old native proof lists. A claimed executable implementation must still match the stated array and primitive-row operations.

## Packing and finite suppliers

For new flat proof packets, choose field width from the maximum field BIT length and the row/header bounds. Do not choose width proportional to the largest numerical formula code. The exact old twelve-field layout requires only fields<2^w and n,w<2^w, so a polynomial width is admissible. The resulting exact packet length w*(4+12*n) is polynomial and can be funded by a fixed Omega1 capacity.

The new pair is defined by a bounded graph rather than by the old Cantor multiplication term. The revised AX checker must include its fixed-depth bounded intermediate graphs. This is a concrete arithmetization obligation, even though the numeric pair bound and the necessary capacities have been established.

For each fixed supplier proof, first perform the supplied-proof transfer. Its endpoint has the same binding incidence with labels changed by the injective Phi. If free labels differ from the desired canonical endpoint, universally close those free coordinates in the already closed proof, freshen the entire universal prefix and local binders, then instantiate legally. Only afterward align bound names by the reviewed Alpha/Norm compiler. A free-label change is not alpha-equivalence. If the fixed endpoint has only free a=1, Phi(1)=1 makes that free-label step trivial.

This can supply the finite fixed base needed by the new functional compiler. The global ordinary compiler's key registry, endpoint invariant, primitive emission and polynomial trace still require their own completed paper specification or implementation audit. Physical search coverage and the final state count remain separate.
