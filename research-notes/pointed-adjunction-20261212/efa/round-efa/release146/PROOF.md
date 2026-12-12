# The 146-state ordinary Busy Beaver bound for EFA

Let $E=I\Delta_0+\mathrm{Exp}$ be elementary arithmetic. A refutation uses ordinary classical first-order proofs with unrestricted cuts. Let $H$ assert existence of a full first-halting rectangular history of [this binary table](machine.tm) from blank tape. The paper result is

$$
 E+\mathrm{Con}(E)\ \vdash\
 \forall b\ \neg\mathrm{Pr}_E(\ulcorner\mathrm{BB}(146)\le\dot b\urcorner).
$$

The same holds for exact values, since they include the corresponding upper bound. The dot denotes numeral substitution, in either the ordinary binary or literal successor convention. Each fixed larger machine size follows by renaming the terminal and padding with inaccessible rows. This statement covers nonstandard proof codes and moves in the internal arithmetic. It asserts neither optimality nor both directions of undecidability of the halting sentence.

We use the two elementary transformations

$$
 E\vdash \mathrm{Ref}(Q)\to H,\qquad E\vdash H\to\mathrm{Ref}(E).
$$

The [logical argument](../../../calculus-syntax/proof.md) also gives a route to $H\to\mathrm{Ref}(Q)$ by interpreting irreflexive adjunctive set theory. The numerical result below uses only the two displayed arrows. In particular it does not identify nonhalting with ordinary $\mathrm{Con}(E)$ inside EFA.

## Which facts are inherited

The donor is the [141-state PA implementation](https://github.com/elliotglazer/busy-beaver/tree/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/pa141-20261210). We use its [register program, scheduling argument and unary file induction](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/pa141-20261210/DIRECT.md), with the new formula and controller checks below. The old PA interpretation is unnecessary. We supply elementary size bounds for this use of the scheduler. The new proof theoretic input is the [three-scheme pointed-adjunction proof](../../../calculus-syntax/proof.md). Its positive modal suppliers predate the change of gate. The last step uses the [internal numerical proof argument](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/weak-bb-bounds-20261129/README.md) with this particular machine.

## The new literal and its logical interface

Let $K(a,b)=(a+b)(a+b+1)/2+b$. Write $f,g$ for its projections, $S(v)=K(0,v)$, and $I(a,b)=3K(b,a)+3$ for implication $a\to b$. Write $[i]a=I(a,i)+1$ and $M(i,d)=I(i,d)+2$. These are disjoint and above both children. Numeral 0 is true and 1 and 2 are false. Uppercase $C,D,H_0,J$ mean the formulas with respective numbers $c,d,h,j$. In this section $H_0$ is a formula slot, distinct from the halting assertion.

Start with 0 and the following three schemes. The only rules are detachment and generalization of proved formulas at arbitrary numerical labels.

$$
\begin{aligned}
O &= ((C\to J)\to D)\to((D\to C)\to(H_0\to C)),\qquad j\le d,\\
B &= [d][c](([d]C\to H_0)\to H_0)
     \to (([d][c][d]H_0\to(H_0\to C))\to C),\\
G &= ((x\to[c]x)\to[c]([d]L\to((y\to r)\to C)))\to(D\to C),\qquad c\ne h,\\
x&=M(h,d),\quad y=M(c,d),\quad z=M(d,d),\quad r=[c]H_0,\\
L &= \big((y\to x)\to(((z\to x)\to y)\to C)\big)
     \to((x\to r)\to C).
\end{aligned}
$$

The ordered and modal schemes and all of $G$ outside $L$ stay fixed. The symbolic stack replay in [verify.py](verify.py) starts from indeterminates $T=t,H=v,D=u$, adds $u$ to $v$ to form $h$, and uses $j$ then $d=j+\delta$. It checks the exact four saved terms $t,[u]v,O,B$ and final candidate $G$. The compared labels are $c,h$. Distinctness is essential. If they coincide, the guard hardware forces a failing detachment before the candidate can be used.

Here is the full check specific to the new matrix. For true $C$ it holds identically. For false $C$ it says

$$
 ((y\to x)\land ((z\to x)\to y))\ \lor\ (x\land\neg r).
$$

With $z$ true, old-member retention $y\to x$ and the upper constraint $x\land r\to y$ imply $L$. If $x$ is false, retention forces $y$ false and $z\to x$ is false. If $x$ is true either $r$ is false or $y$ is true. Conversely for arbitrary $z$ with $C$ false both disjuncts imply retention and the upper constraint. In the diagonal use $h=d$ the atoms $z$ and $x$ are literally identical. With $r$ true only the first disjunct remains and it implies $y$. These implications are also checked on all 32 valuations of the slots in $L$.

For the forward interpretation in $E$, take $M(h,d)$ to assert that the bit indexed by the value of variable $d$ is absent in variable $h$. This is irreflexive membership, so $z$ holds. At $d=c$ the gate is immediate. Otherwise suppose $D,\neg C$ and remember the value $p$ of $d$. Since $c\ne h,d$, $x\to[c]x$ holds. Start from the old set at $h$, or the empty set if $h=d$. Choose the output at $c$ to be that set when $r$ at $p$ holds and that set with $p$ adjoined otherwise. This choice uses ordinary excluded middle on the displayed instance of $r$, without evaluating formulas uniformly. The formula $r$ is invariant under changes of the output. Retention and the upper constraint hold throughout the variation of $d$, since the only possible new member is $p$ and there $r$ was false. At the saved point $y\to r$ holds. The formula numbered $c$ has no free occurrence of its own label by strict descent, so it is still false there. This contradicts the outer $c$-box. Fixed proofs of setting a bit and the ordinary translation of $O,B$, detachment and generalization therefore turn a native proof of 1 into an $E$ refutation.

For the converse the cited three-scheme proof uses the diagonal to obtain an empty object and complementary control settings. Under a true source control the lower and upper constraints force exact copy. With a temporary source whose control represents a negated formula, they give the two inclusions for pointed adjunction, and $y\to r$ forces the point when the source test fails. The [syntax proof](../../../calculus-syntax/proof.md) gives the exchanges and discharges of the separate control hypotheses, two masked probes, equality and the translation of arbitrary first-order deductions including cuts. Its proof-size bound is essential here. A fixed number of traversals of flat formulas and proof trees with boundedly many recursive subcalls on strict subterms has elementary growth. Numerical constructors applied along a path of length $m$ have a bound $(m+C_0)^{C_0^m}$ for fixed $C_0$ once the flat syntax and label indices are included in $m$. Numerical formulas need not be recursively expanded as fresh binders at each proof line. Thus an ordinary $Q$ refutation yields a native proof of 1 with elementary bounds on all arrays and bounded verification in $E$.

## From table to arithmetic instructions

The 146 working states are 0 through 145. The only terminal transition is from working state 71 reading zero, writing zero, moving left and entering 146. It counts as a step. [The generator](make.py) verifies the donor hashes after normalization of line endings, splices the postfix program and applies [the listed changes](patch.json). In donor numbering the patch lists 65 modified or added actions. The grammar was rebalanced and 5 working labels added. The reachable working labels are ordered densely and the terminal is renamed. The 135-symbol source word is byte-identical to the 147-state intermediate solution after LF normalization. Only its physical decoder changes in this optimization.

At step 11,832 the head is at $-8$ in state 57. Call that head position cell 39 of a 48-cell window numbered from 0. Exactly cells 0 through 38 and 41 through 46 are one within that window. Beyond cell 0, reading towards the left, are 19 ones, two zeros and the registers $W,Y,T,L,A,D,H,X$. Each register $v$ uses $v+1$ ones and one zero. Initially $W=9,T=3$ and the rest vanish. All farther cells are zero.

The outward leg starts at state 57 on cell 39 and stops on reaching the terminal or cell 0. The endpoint in the latter case reads one. For block $j$ from zero its state must be $9+j$ on increment and $18+j$ on decrement. The exterior excursion returns to cell 0, still a one, in state 26 for success or 27 for a failed decrement. An inward leg then continues until state 57 on cell 39. Passing that point during an outward leg does not count as return.

The file induction uses the exact selector and carry rows checked by the verifier. Each selector skips the two gate zeros and the intervening separators before the chosen run. On increment, 41 scans the run and fills its separator, and 2 transfers the separator one cell left across each following run, extending the last one on blank. For a decrement, 3 and 4 inspect the next two cells. On a minimum run, state 7 returns over the unchanged file via 3 and 4 stopping at the double gate. Otherwise 4 erases the second one. In both successful paths the marker just left of 6 propagates back over each one or pair 01 by the cycles $6,6,5,2,4,6$ or $6,5,2,4,6$. The double zero leaves a shifted gate, with one extra padding one, and control enters 26. These are the same unbounded file cases as in the donor. Each complete instruction costs positive time bounded linearly in the occupied interval including gaps and grows it by at most two.

The finite closure starts at register instruction 21. For every reachable instruction and 48-bit window, [verify.py](verify.py) tests the outward endpoint, both possible returns of each decrement, the single increment return, all jump targets, and the halt. There are 1,725 pairs and 4,233 legs with a maximum of 123 controller moves in one leg. The exact file rows and this closure, together with the induction, suffice for arbitrary register values. The additional 8,224 sample file checks are diagnostics.

## From arithmetic instructions to commands

At positive stack register $W$, $X=A=0$ and the cursor is $S(Y)+L$. The primitive reader advances $K(X,Y)$ by one per unit drained. The inverse pairing routine uses the diagonal lengths in reverse. A push replaces $W$ by $K(T,W)$ and clears $T$. Combining the top two operands with the three increments per pair unit, including the final unit, constructs $I$. Read a digit by $f$ and keep $g$ as next cursor. The unchanged program around the postfix word has these command effects.

* A zero is a shift. It halts at $T+H=1$. Otherwise it moves $H$ into $T$ and pops the stack into $H$.
* A one followed by $z$ is detachment, written $\mathrm{MP}(z)$. Increase $D$ by $z$. Compare $H$ with $I(T,D)$. On equality push zero and set $T=D$. On failure set $T=0$ without a push. Clear $H$ in both cases.
* An $\mathrm{AX}(c,\delta,j)$ uses digits $c+2,j,\delta$. With initial $T=t,H=v,D=u$ save $t,[u]v,O,B$ in order. Put $h=v+u,d=j+\delta$. End with $H=0,D=d$. At $c\ne h$ the new $T$ is $G$. The residual cursor is $S(c)+s$, where $s$ is the raw remainder after the three digits. At $c=h$ read one further digit from this residual cursor and add it to $d$ in a compulsory detachment against $H=0$. The positive implication code guarantees a miss. Thus no forbidden instance of $G$ becomes available.

The first two shifts have test sums 3 and 0. Indeed $9=K(0,3)$ and $3=K(2,0)$. They expose $W=0,H=2$. At $W=0$, call $H=e,L=m$. Renewal erases $T$ and drains $H$, giving $T=e+1,A=e,H=0$ with initial cursor $e+m$. The first command is necessarily AX with $c=e+f(e+m)-2$. Its first saved value is the positive bottom $e+1$. A push over a positive stack remains positive even for a zero operand. Each continuing shift can expose that bottom only by a pop, and renewal takes place before the exposed value could be used. The next renewal index is $e+1$.

Induction now gives native proofs of the active values $T,H$ at each command test after renewal and of all entries above the protected bottom. In the forced AX the exceptional $e+1$ is protected, and the generalization uses zero. All subsequent uses of detachment and generalization respect the proof invariant. At a detecting shift exactly one of $T,H$ equals 1. Parsing a supplied first-halting trace therefore prints a native proof of 1. Induct on the length of the supplied trace. A segment predicted to pass the first halt without stopping contradicts determinism. The parsed register entries and stack subvalues are bounded by the length plus a fixed constant. All formula calculations per command are fixed compositions of polynomial constructors and projections. The log of proof lines can retain references to earlier derivations. These give elementary bounds even on internal traces.

## Compiling a native proof

Expand references to a tree if necessary. A proof of length $v$ has at most $(v+2)^{v+1}$ tree nodes after expansion. Use the following abbreviations.

$$
 F=\mathrm{AX}(0,0,0),\qquad Z=\mathrm{AX}(0,0,1),\qquad
 P=F\ \mathrm{Shift}^3\ \mathrm{MP}(0),\qquad R=P\ \mathrm{Shift}^2.
$$

Include a compulsory zero digit exactly at planned collisions. From known registers $P$ saves $T$ and clears $T,H,D$. Its three shifts leave $O$ and the previously saved box in $T,H$, and the comparison misses by residue. The two further shifts in $R$ restore the old $T$ and pop a previous head into $H$. Any prior detection already suffices.

Starting with $T=H=D=0$ over a protected tail, leave the conclusion in $T$ with $H=D=0$ and unchanged tail.

* Zero takes no commands. For a leaf first use $\mathrm{MP}(h)$ and $\mathrm{AX}(c,d-j,j)$, with $j=0$ permissible for $B,G$. Obtain $O$ by three shifts then $R$, $B$ by two shifts then $R^2$, or $G$ by $R^4$ with $c\ne h$.
* To generalize the compiled operand at $i$ append $P$, $\mathrm{MP}(i)$, a shift, $F$, and four shifts.
* For detachment compile the major $I(a,b)$, apply $P$, compile $a$, and apply $R$, $\mathrm{MP}(b)$, $R$. The match pushes the zero needed by the final $R$.

Append a detecting shift after a proof of 1. Compute collision choices forward, continuing the planning calculation through any earlier detecting shift. Encode the body backwards. Given desired next cursor $v$, a shift needs $S(v)$, an MP needs $K(1,K(z,v))$, and AX needs $K(c+2,K(j,K(\delta,s)))$ with $s=v-S(c)$ in the regular case and $s=S(v)-S(c)$ for a compulsory zero. Take the final cursor at least 20, the command count plus two and $S(C_{\max}+1)$ for the largest parameter $C_{\max}$. Each positive ordinary cursor strictly decreases in execution, in particular because $K(c+2,b)>S(c)+b$. The backwards subtractions are therefore defined. Call the encoded body $w$.

Prepend $\mathrm{MP}(1)\ \mathrm{MP}(1)\ Z^{2w-3} F\ \mathrm{MP}(0)$. The first MP can hit but clears $H$ and makes $D$ positive. The second misses. Each $Z$ avoids collision and leaves $D=1,H=0$. The $F$ clears $D$ without collision, and the final MP misses. The prefix thus protects the body by excess saves and prepares the three zero registers. It uses exactly $6w$ digits at most two. Write $u$ for the padded cursor and $u_i=g^i(u)$, so $u_{6w}=w$.

## Why the scheduler reaches this cursor

For clarity we give the estimates needed for the internal bound. Write $\mu(v)=\max\{b:S(b)\le v\}$. Then $g(v)\le\mu(v)\le\lfloor v/2\rfloor$. Put

$$
 a=S(u)+2,\qquad b=K(a,0),\qquad N=S(b),\qquad E_0=N-10u.
$$

For $e+m\le N$, the cursor immediately after the forced command is at most $S(2N)$, even in the collision case. If $t$ more AX commands occur before exposure, the four saves of each including the forced AX require at least $4+4t$ shifts. A shift acts by $g$, and other commands can only decrease a positive cursor. Once zero is reached only shifts remain. Thus the next residual satisfies

$$
 m'\le\mu^{4+4t}(S(2N))\le\mu^{4t}(2u+2)
$$

because $2N\le S^3(2u+2)$. This brings us to $e=E_0$ with $m\le2u+2$ unless detection already occurred.

In the final region put $k=N-e-m$. For $1\le k\le10u$ the identities $N-k=K(k,b-k)$ and $b-k=K(k-1,a-k)$ give

$$
 c_0=N-m-2,\qquad j=k-1,\qquad\delta=f(a-k),\qquad s_0=g(a-k).
$$

In particular $d\le 11u$ and $s_0\le u$. After a forced miss, a positive raw remainder $s$ compels a further AX, since $S(c)+s=K(c+2-s,s-1)$. Its parameter is $c-s$, its two fields sum to at most $s-1$, and the next raw remainder is $g^2(s-1)$. The total parameter drop is below $2u$. The incoming $H$ is zero and the small previous $D$ rules out collision at every such command. At zero raw remainder a shift gives a bare cursor at most $N$.

From a bare cursor at most $N$ the total MP increase before the next AX is at most $b$. Indeed after the first tag the field cursor is at most $b$ and $f(v)+g(v)\le v$ telescopes. If any AX occurs, consider the last one. Its fields sum to at most $b$, and a possible compulsory field plus all later MP increases cost at most $b$ since the effective cursor is at most $N$. Thus at exposure $D\le2b$ after a forced miss. A forced collision at $E_0$ with $s_0=0$ gives the same estimate. With $s_0>0$, the compulsory field is $c_0+2-s_0$. It produces $D=N+k-1+\delta-m-s_0>N$, since at $E_0$ we have $k=10u-m$ and $m\le2u+2$. This remains above $N$ until any subsequent AX, to which the last-AX estimate applies. Thus the next forced command has incoming $D$ at most $2b$ or above $N$, different from $c_0=N-m-2$ with the new $m\le2u+2$. This starts and maintains the forced-miss condition after $E_0$.

For $k\ge2$ we claim $m'\le\max(0,k-3)$.

* For $k>2u+5$ use the universal estimate above.
* For $u+2\le k\le 2u+5$ at least one more AX occurs. Even if $s_0=0$ the shift yields $c_0=K(m+2,b-m-2)$ with at least three stack entries remaining. Thus $m'\le\mu^4(2u+2)\le u-1$.
* For $2\le k\le u+1$ put $p=k-2$. Then $s_0=u-p$. Let $t$ be the least positive index with $u_{2t}\le p+t$, which exists by $3w$. Before $t$ the raw remainders are $s_i=u_{2i}-p-i>0$. To pass from one to the next when $i+1<t$, apply $K(q,v)-j=K(q+j,v-j)$ twice using $j=p+i+1$. At least $t$ additional AX commands therefore occur. The digit bound through $6w$ gives $\mu(2u_i+2)\le 2u_{i+1}+2$ for $i<6w$. Iterating this $2t$ times and then using the halving bound a further $2t$ times gives
  $$
   m'\le\mu^{4t}(2u+2)
      \le\left\lfloor\frac{p+t+1}{2^{2t-1}}\right\rfloor .
  $$
  For $t=1$ use $p\ge w-1$. For $t\ge2$ the last integer is less than $p$ when $p>0$ and zero for $p=0$.

Since $e$ increases by one, the claim preserves $e+m\le N-2$ or reaches $e=N-1,m=0$. At that renewal $k=1$ and the forced miss has $c=N-2,j=0,\delta=u+1,s=0$. One shift leaves $D=u+1$ and cursor $N-2=K(2,K(1,K(0,u)))$. This forces a safe $Z$, launching the padded prefix. The proof body then runs to detection if detection did not occur earlier.

## Why fixed-height exponentiation suffices

Let $m_0$ bound the expanded native proof, labels, planned commands and terminal cursor. It can be chosen elementary in the original ordinary proof code by the syntax estimate above. Forward planning tracks stack values as entries. Every command applies fixed polynomial operations and projections. Repeated pairing to encode $w$ for at most a fixed multiple of $m_0$ digits costs at most $(m_0+C_1)^{C_1^{m_0}}$ after increasing the constant. Constructing $u$ by $6w$ more pairings costs at most $(w+C_2)^{C_2^{6w}}$. These are fixed compositions of elementary functions. After $k$ squarings the resulting power has exponent $2^k$, so the tower height is fixed.

The number of renewals required is at most $N$. Each renewal executes one forced AX, then at most $S(2N)$ commands starting with positive residual cursor. Each such command can add at most four entries. At zero only shifts remain. Thus
$$
 J=2+N(5+5S(2N))
$$
bounds the commands to detection.

Each individual register command, including any compulsory field, has a fixed polynomial bound in its incoming maximum plus a suitable constant. In the reader each unit drained either steps along the current diagonal or transfers a run back into the other component. Diagonal lengths are at most the starting sum plus the number of units drained plus one. Pairing runs through at most the triangular number of that sum plus one full diagonal. Transfers and comparisons have linear costs in current operands. A formula word has fixed length 135, so its successive use of these primitives still has fixed degree. Count renewal work with the forced command. Bound the next register maximum plus cumulative instruction count by $V^D$ for a constant $D$, where $V$ is the current such sum with a sufficiently large offset. This gives $V_0^{D^J}$ as a bound. The padding growth and linear exterior time make the raw move bound polynomial in that last number. A rectangular history of $t$ moves has $O((t+1)^2)$ bits for a fixed table. The arrays of calculations, their proof records and the full history therefore have elementary bounds. All induction claims above can be stated on arrays bounded by these estimates and proved by bounded induction in $E$. This supplies the internal direction from a $Q$ refutation to $H$.

## Excluding numerical proofs

The two arrows at the beginning give $E+\mathrm{Con}(E)\vdash\neg H$ and $E\vdash\neg H\to\mathrm{Con}(Q)$. A further step concerns actual **codes of proofs**. Use the [written elementary interpretation argument](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/bb191-independence-20261128/pa/191-interpretability.md). It uses [Visser, §5, p. 415](https://doi.org/10.1007/s11225-012-9385-z) for a fixed interpretation of $E+\neg\mathrm{Con}(S^1_2)$ in $E$ and the ordinary comparison $E\vdash \mathrm{Con}(Q)\to\mathrm{Con}(S^1_2)$.

Given an $E$ proof of $\mathrm{Con}(Q)$ one can therefore append a fixed derivation of contradiction in that extension and interpret the derivation back into $E$. The cited argument gives an elementary size bound on printed derivations for the ordinary induction scheme as well as finite axiom banks. Its large evaluator bounds are terms printed into proofs, requiring elementary work on strings. It gives in $E$

$$
 \mathrm{Pr}_E(\ulcorner\mathrm{Con}(Q)\urcorner)
 \to \mathrm{Pr}_E(\ulcorner\bot\urcorner).
$$

Now work in $E+\mathrm{Con}(E)$. A proposed $E$ proof of a numeral upper bound $b$ specializes to the fixed table. Simulate it for $b$ moves. Since $\neg H$, this produces a surviving prefix, including the trivial prefix for $b=0$. Print an $E$ proof of the prefix by checking the concrete transitions and use determinism to exclude all shorter first halts. The proof size is elementary in $b$, and recovering $b$ from a binary numeral costs at most exponential growth in the literal length. Appending these facts to the proposed bound yields an $E$ proof of $\neg H$ and hence one of $\mathrm{Con}(Q)$. The displayed implication gives an $E$ refutation, contradicting $\mathrm{Con}(E)$. The transformations are uniform in $b$ and the supplied proof. No soundness premise about existential arithmetic sentences enters the argument.
