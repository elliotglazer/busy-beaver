# A separation for the stride-three machines

Fix the [PA141 scheduler](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/pa141-20261210/DIRECT.md) with the verified three-scheme adjunction gate, e.g. the 147-state table with SHA-256 `be34bae34ef34105629d4da5cf606e5a624552bcb2e2a68f90fc978cf94eb478`. Write $H$ for existence of a complete ordinary blank-tape first-halt rectangle and $\mathrm{Ref}(Q)$ for existence of an ordinary first-order refutation of Robinson arithmetic Q with unrestricted cuts. Count bits using the existing flat encoding, with references to earlier proof lines. Write $|x|$ for binary length, $|0|=0$. Let $B=I\Delta_0+\Omega_1$ in the usual first-order language.

**Claim.** $B+\mathrm{Ref}(Q)+\neg H$ is consistent. In particular $B$ does not prove $\mathrm{Ref}(Q)\to H$. This is compatible with the [forward implication](finite-U.md) in B, with the reverse implication in EFA, and with the B numerical Busy Beaver deduction. The separation uses only the direct extraction of a Q refutation from a supplied halt. It does not depend on the Q-to-native direction or on reaching the target epoch.

## The relevant proof is small

The key estimate in EFA is
$$
 \mathrm{Rectangle}(h)\ \Longrightarrow\
 \exists q\ \big(\mathrm{QRef}(q)\land |q|\le P(||h||+1)\big)
$$
for one fixed polynomial $P$. The *outer* bars in $||h||$ take the bit length of the bit length. Temporary verification arrays in the construction may take polynomially many bits in $|h|$. Only the final proof has the much smaller bound.

Consider a supplied rectangle of $t$ steps, so $t\le |h|+O(1)$. Each physically reached register value is $O(t+1)$ by the unary encoding. The [trace extraction](three-leaf-resources.md) allows polynomial numerical bounds in $t+1$ for the fields of any one command, including intermediate terms. It gives the two harmless bootstrap shifts. We need proof annotations **only from the last renewal onward**. At each renewal the stack is empty, and the preceding top and cache data are cleared in forming the new protected bottom and the epoch and cursor parameters. The inherited offset $D$ requires no annotation. In the forced AX the cache is zero with a proof of truth, and the saved old top is the protected positive bottom. All subsequent saved heads other than that bottom receive proofs from the current epoch. On a collision the provisional gated term is discarded on a compulsory miss against zero. Exposing the bottom by a continuing shift would force another renewal before any use. Thus earlier epochs need contribute no line of the native proof, including when the final halt is detected by a shift that would otherwise expose the bottom.

After the first forced AX of this epoch put $v=S(Y)+L$, the effective cursor at the next ordinary command. For the following equations $K(a,b)=(a+b)(a+b+1)/2+b$, $S(b)=K(0,b)$, and $f,g$ are the projections of $K$. In particular $g(v)\le v/2$ and $v=S(c)$ implies $f(v)=0$. The cursor after the forced AX is at most polynomial in $t+1$. Within this epoch a continuing positive-cursor command decreases $v$ strictly.

* Shift and MP give $g(v)$ and $g^2(v)$ respectively, both at most $v/2$. A detecting shift may be counted separately.
* For AX put $f(v)=c+2$ and $r=g^3(v)$. With $b=g(v)$ we have $v=K(c+2,b)>S(c)+b$. On a collision the new cursor is $g(S(c)+r)\le v/2$. On a guard success it is $S(c)+r$.
* Call a continuing positive step slow if its successor is greater than $v/2$. It is therefore a guard success. Necessarily $c\ge r$. Indeed $b\ge4r$, so $c<r$ implies
$$
 2(S(c)+r)\le 2(S(r)+r)=r^2+5r\le S(4r)\le S(b)\le v .
$$
If $r=0$, the next tag is zero and there cannot be a consecutive slow step. If $r>0$, then
$$
 S(c)+r=K(c+2-r,r-1).
$$
The new tag is at least two, and the new AX remainder is $g^2(r-1)\le(r-1)/4$. Thus in every run of consecutive slow steps the binary length of the remainder falls strictly between successive steps.

Set $m=|v_0|$ for the ordinary cursor just after the forced AX. The number of continuing steps at positive cursor which are not slow is at most $m$, since each decreases the bit length. There are at most $m+1$ slow runs, each of at most $m+1$ steps, allowing a last remainder zero. These counts are upper bounds for every prefix as well. At cursor zero only shifts remain. Each continuing shift pops $W$ to $g(W)\le W/2$ while it is positive, so this tail takes $O(|t|+1)$ commands. Including the initial forced AX and a final detecting shift, the last epoch takes only $O((|t|+1)^2)$ commands. All estimates are by bounded induction on fields of an already supplied finite computation.

There are constantly many native lines per command. Each field has $O(|t|+1)$ bits. Full decoding of the arithmetized formulas is cheap as well. A parent with positive child $u$ is at least $3u(u+1)/2$, so if the parent has bit length $s$ the child has length at most $(s+1)/2$. Each child is strictly smaller in bit length, including the small cases of the constructors. An explicit bound on the number of nodes is $16(s+1)^2$. Check $s\le3$ directly, then use $1+32((s+3)/2)^2\le16(s+1)^2$ for $s\ge4$. A label in a binder or incidence test is an identifier. Consistent injective renaming of the identifiers to a short initial segment after decoding avoids any cost for long variable names even in a unary naming convention. Numerical tests on labels are performed on the original packet before this renaming.

The [finite relational proof translation](finite-U.md) incurs only polynomial growth on this printed packet. It uses fixed interpretation lemmas, first-order templates and free-variable lists. Earlier lines are shared and cuts are preserved. The final ordinary Q proof thus has length polynomial in $|t|+1$, giving the stated estimate. In this application EFA can use the long input rectangle during all the checks. No assertion about short running time for the extractor on a succinct input is needed.

## A polynomial cut

This is the [same obstruction as for 187](../arithmetic/Separation-187.md#a-short-history-obstruction). The respective estimates on all accepting computations use different properties of the two schedulers.

By [Wilkie and Paris, as stated in Buss §4.3, p. 139](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf#page=61), EFA does not prove the ordinary consistency of Q. Use a model $M$ of $\mathrm{EFA}+\mathrm{Ref}(Q)$. Let $p$ be its least Q-refutation code, found by bounded minimization below any supplied witness. Its length $n=|p|$ is nonstandard, since Q has the standard natural-number model and all standard proof tests agree. Define externally
$$
 J=\{x\in M: |x|\le n^k\ \text{for some positive standard }k\}.
$$
This is an initial arithmetic submodel closed under smash. For example $|2^{|x||y|}|=|x||y|+1$, so one more power of $n$ above the sum of the two exponents suffices. Bounded formulas in the arithmetic language are absolute and bounded induction is inherited, by taking a least counterexample on an available interval. Thus $J$ models B. The fixed bounded ordinary proof and rectangle predicates are absolute as well. If a checker uses polynomial-bit arrays or fixed iterations of smash, their bounds still lie in $J$. Consequently $J\models\mathrm{Ref}(Q)$, with witness $p$.

If $J\models H$, some rectangle $h\in J$ passes the same checks in $M$. For a standard $k$ we have $|h|\le n^k$, hence $||h||\le k|n|+1$. Applying the estimate *in $M$* gives a Q-refutation with length at most $P(k|n|+2)<n$. The strict inequality holds for any nonstandard $n$, by the elementary eventual dominance of $2^{m-1}$ over each fixed polynomial in $m=|n|$. This contradicts the choice of $p$. Hence $J\models B+\mathrm{Ref}(Q)+\neg H$.

The same cut works at once for each standard machine admitting this elementary short-proof estimate. The use of explicit histories is essential. No transfer to a compressed halting predicate follows from the argument.
