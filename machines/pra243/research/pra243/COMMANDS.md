# From register histories to the eleven Horn schemas

## Command interface and literal rows

Write p(a,b)=(a+b)(a+b+1)/2+b. The inverse scans triangular bands, assigning to k=Tri(m)+j with j<=m the pair (m-j,j). Successor increments j until the diagonal is exhausted, then starts the next band. These equations, proved by ordinary numerical induction on k, give both inverse identities and each component <= k, including p(0,0)=0. Binary programs, syntax trees and the finite annotated proof stacks below can separately be encoded by ordinary length-prefixed finite strings, whose copying, simultaneous substitution, lookup, concatenation and bounded tests are primitive recursive.

The physical source is a lexicographically ordered prefix-free tree with 3,954 leaves numbered from 0. At path u let cut(u,b,k) drop the suffix beginning at the kth occurrence of b from the right, with k=0 the identity. Locate(p) is the leaf whose path agrees with p up to omitted or added trailing zeros. Next(p) locates the path before the last zero with a one appended. CI r increments and takes Next(u). CD r on zero takes Next(cut(u,0,1)), and on positive decrements and takes Next(u). CB k takes Next(cut(u,0,k)); CC k takes Locate(cut(u,1,k)); CH enters an absorbing halted control for counting histories. The portable row binder verifies every application is defined and every instruction block below has its claimed individual edges; CH at 10 is its only source halt.

Write B(n,l,(t,w,d,h)) for site25 with registers[n,t,w,0,d,h,0,0,l]. The zeros A=X=Y are the preserved boundary scratch invariant; none of the other six values is constrained or discarded.

    Command ::= Shift | MP(x) | AX(c,x,y).
    StepP uses the eleven f_i below and the natural Cantor pair and inverse.
     SHIFT:
       if t+h=1 return none;
       otherwise return some(h,(decode w).2,d,(decode w).1).
     MP(x):
       put v=d+x;
       if I(t,v)=h return some(v,pair(0,w),v,0);
       otherwise return some(0,w,v,0).
     AX(c,x,y):
       put a=d+x,b=h+y,G=if c=a or c=b then0 else13948,
           ws=foldr pair w [f11(a,b,c),...,f1(a,b,c),2,t];
       return some(G,ws,0,0).
    Only Shift can return none.

Define runP([],s)=some s and runP(c::cs,s)=(StepP(c,s)).bind(runP(cs)). No decoder or execution rule is conditional on a store being a proof.



    Put a=d+x, b=h+y. Let f1,...,f11 be these exact current Horn constructors,
    with C=4pair, P=4pair+3, It=E=4pair+2, I=4pair, Z=0,Suc=5,Lft=1,Rgt=9,
    id=P(1,9), base=P(0,id), advance=P(C(5,1),9):
      f1 = E(C(C(a,b),c), C(a,C(b,c)));
      f2 = E(C(0,a),0);
      f3 = E(C(1,P(a,b)),a);
      f4 = E(C(9,P(a,b)),b);
      f5 = E(C(It(a,b),base),a);
      f6 = E(C(It(a,b),advance),C(b,It(a,b)));
      f7 = I(E(c,a),I(E(c,b),E(a,b)));
      f8 = I(E(a,b),E(C(a,c),C(b,c)));
      f9 = I(E(a,b),E(C(c,a),C(c,b)));
      f10= I(E(C(1,a),C(1,b)),I(E(C(9,a),C(9,b)),E(a,b)));
      f11= I(E(C(a,base),b),
              I(E(C(a,advance),C(c,a)),E(a,It(b,c)))).
    

The register file is [N,T,W,A,D,H,X,Y,L]. At 25 zero L moves N to L through X, restores N and increments N, taking 7N+4 instructions; positive L decrements once and takes two instructions. Both reach 34 with X=0. The reader at [34,48) splits this seed into (q,L) and adds q to initially zero A. Tests at 48 and 49 route 0 to 3942, 1 to 3835, and c+2 to 50 with A=c. All three return at site 25 with A=X=Y=0 or halt. The primitive loops and their fuel are given further below.

At the AX entry the stream is p(y,p(x,L)), also for arbitrary numbers by the two inverse identities. The direct row partition [50,3800) gives 356 fixed macros. A push takes old T onto W and clears T. A cons removes a visible stack item k and sets T=4p(k,T). Copies add A,D,H respectively to T without changing the source register. The two readers add y to H then x to D, retaining the exact stream remainder. Interpret this fixed sequence as an expression calculation in independent variables T,c,d,h,x,y over an arbitrary old stack W. Every cons pops an explicitly pushed expression. The independent equation check at 3800 gives T=13948, with all eleven f_i in reverse chronological order above the dummy 2, the saved T and the unchanged W. This calculation uses pair inverses on the explicitly annotated push entries, including zero pairs. The 35 rows at 3800 duplicate c, compare first b then a to c, clearing T on each match; they clear c,a,b,X,Y then jump by 3941 to 25. The guard therefore returns the stated G on both-equal, one-equal and both-unequal cases. The initial run enters 50 directly, with logical registers [4,0,0,0,0,0,0,0,0]. The same AX body yields the boundary with n=4,l=0,t=d=h=0 and stack [f11(0,0,0),...,f1(0,0,0),2,0] over zero.

At MP sites 3835–3848 read the stream head into D, giving v=d+x. Sites 3849–3867 push T, 3868–3874 copy D into T, 3875–3901 cons the saved top into I(t,v), 3902–3904 drain T into X, and 3905–3914 compare H and X clearing both. Inequality jumps to 3941. Equality proceeds through 3915–3933 to push zero, then 3934–3940 copies v into T and also takes 3941. This proves the full MP contract even at zero. At Shift 3942–3951 drain T into X, H into T and X, then X into H; thus T=old h and H=old t+h. Sites 3952–3953 set X=1 and jump to 0. The compare at 0–9 clears H,X and reaches CH10 precisely when old t+h=1. Otherwise [11,25) splits the stack W into H and W, retaining T=old h. Every instruction is in one of these literal blocks or the identified 356-block sequence. The full row proof of the test, reader, pair and move circuits uses the elementary counter invariants below; these are common to all occurrences.

## Generating any Horn proof as a command word

    Define the finite words:
     POP     = AX(0,0,0); Shift^14;
     PUSH    = AX(0,0,0); Shift^12; MP(0);
     DISCARD = MP(1); AX(1,0,0); Shift^13; MP(0).
    Then:
     POP(t,pair(z,w),d,h) = (t,w,0,z);
     PUSH(t,w,d,h)       = (0,pair(t,w),0,0);
     DISCARD(t,w,0,0)    = (0,w,0,0).                           [STACK]
    Each equality asserts normal return, not "return or halt".

Here is the guard-sensitive calculation. After AX the top is G, Hcache0, Dcache0 and stack[r1,...,r12,t] over w, where r12=2. After j Shifts (1<=j<=12), the top is r_(j-1), cacheH=r_j and the stack starts r_(j+1), using r0=0. Guard1 sees G+0; guard2 sees0+r1; later guards see two entries>=2. Thus all are safe. After Shift13 top2,cacheH=t,stack w. Guard14 sees2+t, always safe; its endpoint has top t and cacheH=(decode w).1. For POP the old w is explicitly pair(z,tail), producing the first STACK line.

For PUSH, after Shift12 the top r11>=2, Hcache2, and stack pair(t,w). MP(0) fails because I(r11,0) has residue0 and cannot equal2. It returns top0 with the same stack and caches0,0, proving its line. For DISCARD, initial MP(1) fails since I(t,1)>0 but Hcache0, yielding (0,w,1,0). AX(1,0,0) then collides with D=1, so its gate0 is safe. After13 Shifts its top2,Hcache0,stack w; MP(0) again fails and clears top and Dcache. This gives the third line for every incoming top and stack.

    For j=1,...,11 define
     SELECT_j(c,a,b)=
       DISCARD; AX(c,a,b); Shift^(j+1); POP^(12-j).
    From any(t,w,0,0) this returns(f_(12-j)(a,b,c),w,0,0).
    Indeed DISCARD makes saved top0. After j+1 Shifts the selected head r_j
    is top; the remaining explicit stack consists of r_(j+2),...,r12,oldtop0.
    Exactly12-j POPs remove that list, preserving selected top and making the
    last popped cache0. Every intermediate guard is covered by STACK and the
    safe head calculation. The caches are0 before AX, so a,b,c are independent,
    unrestricted schema arguments; the source offsets do not restrict them.

Define BRIDGE=DISCARD;AX(1,0,0);POP^13. From(t,w,0,0) this returns(13948,w,0,0): here fresh D=H=0 differs from c=1, and13 POPs remove the12 heads and saved top0 while preserving the bridge.

    Finally define
     APPLY(b)=Shift;Shift;MP(b);AX(b,0,0);Shift^14.
    From(0,pair(a,pair(I(a,b),w)),0,0):
    - first Shift returns top0,Hcache a and stack pair(I(a,b),w);
    - if a=1 the second Shift halts;
    - if a<>1 the second Shift returns top a,Hcache I(a,b),stack w;
    - MP(b) succeeds, giving(b,pair(0,w),b,0);
    - AX(b,0,0) collides with D=b and gives gate0,12 heads,saved b,then0 over w;
    -14 safe Shifts return(b,w,0,0).
    This covers a=0 including I(0,0)=0, and every a>=2. The final value b may
    be1; it is not tested by a Shift until a later command. This is the exact
    three-case MP word, not an appeal to a hidden substitution inference.



First, every H-derivable formula has a positive Horn formula shape. Define finite syntax G with constructors Eq(a,b) for raw natural operands and Imp(A,B) for G-formulas; encode by E and I respectively. Every such code is>=2. Equation and implication roots have different residues2 and0; injectivity of pair identifies the two implication children. Every retained axiom has this shape. For an MP derivation from a and I(a,b), the major premise's shape must be an Imp with children encoded exactly a,b, so b has a G-shape too. This proves the claim by induction on the actual finite derivation. In particular no actual Horn proof antecedent is1.

    For every finite Horn proof p of f, construct a finite word Compile(p) with
    the uniform clean-cache contract
      runP(Compile(p),(t,w,0,0))=some(f,w,0,0)
    for every raw t,w.

Axiom: if p is chronological schema k at(a,b,c), use SELECT_(12-k)(c,a,b). This uses only the exact retained schema, including dummy arguments for a schema ignoring one or more parameters.

    MP: suppose p_major proves I(a,b) and p_minor proves a. Use
      Compile(p_major); PUSH; Compile(p_minor); PUSH; APPLY(b).
    By induction the first proof returns the major over bottom w. PUSH saves it;
    the minor proof returns a over that exact saved-major stack. PUSH yields
    the input of APPLY(b). Since H(a) implies a>=2, APPLY returns normally with b
    and the ORIGINAL bottom w. Its caches are0. This composes actual finite
    words and reproduces only the given axiom/MP tree; no equality rule,
    substitution oracle, or derivability premise is added to the machine.

Any shared finite proof DAG may be unfolded finitely into this construction. That is a size consideration, not a requirement to generate huge explicit words in the present source check. The proof supplies a finite word and its complete store contract by structural induction.

3. A universally halting word from H(82)

    For p proving F=82, define
      W(p)= AX(0,0,0);
            BRIDGE; PUSH; Compile(p); PUSH; APPLY(1); Shift.
    This word is nonempty and its tail after the initial AX is nonempty.

    For EVERY incoming store(t,w,d,h), its first AX returns normally and clears
    the caches, although its produced top and stack may depend on d,h,t,w.
    Let that actual result be(t1,w1,0,0); it is not replaced by zeroStore.
    BRIDGE then returns I(F,1) over w1; PUSH saves it; Compile(p) returns F
    over the saved bridge; PUSH places F above that bridge. APPLY(1) is normal
    because its antecedent F=82, and returns(1,w1,0,0). The final Shift sees1+0
    and halts. Hence
      for all s, runP(W(p),s)=none.                             [UNIVERSAL]
    This universal carried-store quantifier is essential: the scheduler retains
    the store between candidates. No reset of an earlier candidate is assumed.



## Enumerating command words without resetting the carried store

     parse(u) reads selector q first, then MP field x or AX fields y,x;
     residual(0)=[];
     residual(u+1)=parse(u).command::residual(parse(u).next);
     word(n)=parse(n).command::residual(parse(n).next);
     encodeCommand(Shift,L)=pair(0,L);
     encodeCommand(MP(x),L)=pair(1,pair(x,L));
     encodeCommand(AX(c,x,y),L)=pair(c+2,pair(y,pair(x,L)));
     encodeWord([],L)=L;
     encodeWord(c::cs,L)=1+encodeCommand(c,encodeWord(cs,L)).




Expanding pair/decode proves parse(encodeCommand(c,L))=(c,L) for every constructor and residual; each parsed next pointer is <= the input by component bounds. Primitive recursion on a supplied pointer l computes residual(l): for l=u+1 the next pointer is <=u, whence its rank decreases. Induction gives residual(encodeWord(cs,0))=cs. For a nonempty word W its number N=encodeWord(W,0)-1 satisfies word(N)=W. In this W the first command is AX(0,0,0), and its tail is nonempty. Hence N=p(2,p(0,p(0,u))) with u>=1, giving N>=p(2,5)=33. No required witness word lies below the actual counter start 4.

From B(n,l,s) an actual positive fetch-command trace reaches the exact next boundary or CH10. At positive l the residual decreases strictly. At l=0 the seed is n and next N=n+1, so iterating the residual executes exactly word(n) and advances to the next counter carrying its actual final store. Search from the initial 4 through the computed N either stops early or executes W from an arbitrary reached store; the uniform compiler above then halts. In the reverse direction a supplied flat run has boundedly many complete positive command macros, and its final accepting Shift must consequently be reached by these very transitions from the tracked boot stack. The proof-producing annotation for this converse is given in the next section.
