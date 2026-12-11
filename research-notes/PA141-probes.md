# Pointed selection from the PA141 guarded gate

The gate in [DIRECT.md](pa141-20261210/DIRECT.md) ends in $d\to c$. In the older
[modal proof](pa141-20261210/predecessor/MODAL.md) it ends in $c$, in the new variable
names. The new gate supplies the old conclusion only where the row formula
$d$ holds. Choosing a refutable row label would lose precisely the
selection principle needed for the interpretation. Here is a derivation
using two independently controlled row labels. It concerns the implication
from an ordinary refutation to a native proof of 1.

## Modal conventions

Write $[a]X$ for the box whose label is the number $a$, and use
uppercase letters for the formulas numbered by the corresponding lowercase
labels. The ordered implication and fusion rules give the absolute positive
calculus in [MODAL.md](pa141-20261210/predecessor/MODAL.md), through distribution, T,
Four and positive symmetry. Recompute the ordered instances using the
stride-three codes. The inequalities needed there are the child bounds,
their transitive consequences and $0\le n$.

Set $F=[0]1$. A relative theorem $X$ is an absolute proof of
$F\lor X$, where $A\lor B=(A\to B)\to B$. Write
$\neg X=X\to F$. Use the relative classical propositional rules. An
ordinary name codes $[n]0\to F$, absolutely equivalent to $F$.
Reserve ordinary names for controls, disjoint from all object names.

We use three consequences of fusion. All applications of generalization
are to theorems, after discharging any local assumptions.

1. If $F\to A$ holds absolutely and $X$ is a relative theorem, then
   $A\lor[a]X$ holds absolutely. Indeed $F\to[0]A$ by Four and
   monotonicity, so $[0]A\lor X$ is absolute. The long fusion consequence
   gives $A\lor[0][a][0]X$, and T and monotonicity remove the outer
   and inner zero boxes. This admits relative generalization at every
   ordinary name.
2. For any $a,b$, relatively
   $$
   \neg B\ \to\bigl([a][b]X\to[b][a]X\bigr).
   $$
   Lift the absolute implication $X\to([a]B\lor X)$ through
   $[a][b]$, use fusion to get $B\lor[a][b][a]X$, then drop the
   first box by T. In particular the displayed exchange is unconditional
   for ordinary $b$.
3. For $F\to A$ absolute, a relative theorem
   $\langle t\rangle\neg A$ at an ordinary name $t$ admits relative
   generalization at $a$. Apply step 1 to $[t]X$ and step 2 to move
   $[t]$ outside $[a]$. Thus $\neg A\to[t][a]X$. The witness and
   $\langle t\rangle[t]Y\to Y$ give $[a]X$.

At admitted labels we have relative S5 as in the modal proof. In
particular, $X\to[a]X$ implies $\neg X\to[a]\neg X$ by symmetry.
Call such $X$ stable at $a$. A stable conclusion obtained under a
guard $C$ follows unconditionally if $\langle a\rangle C$ is a
theorem. This follows by diamond monotonicity and
$\langle a\rangle X\to X$. Stability is closed under Boolean operations.
Every admitted label commutes with each ordinary one. For the reverse of
step 2 with ordinary $b$, dualize and use the adjunction of each
diamond to its own box, as in the modal proof. We never require relative
generalization at 0.

## The two probes

Write $M(a,r)$ for the **negative** incidence atom. In a gate with
output $o$, source $a\ne o$, and row $r$, the assumptions
$R,\neg O$ give
$$
 M(a,r)\to[o]M(a,r),\qquad
 \langle o\rangle\bigl([r]L\land(M(o,r)\to[o]A)\land\neg O\bigr).
$$
This is propositional extraction from the gate, using an admitted output
for the second formula. Where $\neg O$ holds, the matrix $L$
reduces to
$$
 ((M(o,r)\to M(a,r))\land\neg[o]A)\ \lor\ (M(o,r)\land A).
$$
When using this reduction under a box we establish the guard there too.

For an ordinary control $t$, put $X_t=M(t,0)$. Row 0 is always
active. With output $t$ and source 0 the matrix, specialized by
absolute T at 0, forces $X_t$ at the witness since $[t]0$ is a
theorem. With a distinct ordinary source the point forces $\neg X_t$
since $[t]A\to A$ and $A$ is relatively false. Hence both
$\langle t\rangle X_t$ and $\langle t\rangle\neg X_t$ hold.
The first gate conclusion gives stability of $X_t$ at every other
ordinary name.

Choose distinct ordinary controls $t_v,t_u$. For each probe
$r\in\{v,u\}$, define its label to be the code of $R=\neg X_{t_r}$.
The two codes are distinct and separate from ordinary labels by their
constructor shapes. Each satisfies $F\to R$ absolutely and has both
possibilities at $t_r$, so step 3 admits it. At output $r$, row 0,
source $t_r$, the first gate conclusion gives
$X_{t_r}\to[r]X_{t_r}$ since $X_{t_r}$ implies $\neg R$.
Thus $R$ and its negation are stable at $r$. For any other ordinary
control $s$, under $\neg R$ the same gate gives
$X_s\to[r]X_s$. This implication is stable at $t_r$ by ordinary
exchange, so discharge the guard by $\langle t_r\rangle\neg R$.
In particular each probe guard is stable at both probes.

Use the masked negative atom and its positive counterpart
$$
 M^*(a,r)=[t_r](R\to M(a,r)),\qquad B^*(a,r)=\neg M^*(a,r).
$$
Here the column $a$ is an object name, the opposite probe, or a fresh
temporary column. Under $R$ the masked atom equals the raw atom.
One direction is T. For the other, with output $t_r$ the first gate
conclusion gives $M(a,r)\to[t_r]M(a,r)$ under $R$. The masked atom
is stable at $t_r$ by Four. At any other ordinary name distinct from
the column, the gate gives stability of the raw atom under $R$, which
is itself stable there. Thus $R\to M(a,r)$ is stable there by cases,
and ordinary exchange gives stability of the masked atom. In particular
both controls are absent in the sense of stability.

For $X$ stable at $t_r$ and any admitted $b$, step 2 gives
$[b][r]X\to[r][b]X$ under $\neg R$. Both sides are stable at
$t_r$, so discharge this guard. The reverse follows by duality and
adjunction on this same fragment, which is closed under Boolean operations
and all admitted boxes by ordinary exchange. In particular the two probes
commute on the masked syntax.

To see stability of $M^*(a,r)$ at the opposite probe $q\ne a$, work
under $R,\neg Q$. The gate gives the raw implication into its $q$-box
and $R$ persists there, so the same implication holds for the masked atom.
Discharge $\neg Q$ at $t_q$ first, since $R$ and the implication are
stable there, then discharge $R$ at $t_r$. Thus the usual induction on
free absence works on masked syntax. Use Boolean closure, exchange at
different binders, and Four at rebinding.

## The temporary column and the two uses of the gate

Fix an ordinary source $z$, a probe row $r$, an output $o$ distinct
from both, and a masked formula $\psi$ with no free $o$. The output
can be an ordinary object name or the opposite probe. Choose a fresh
ordinary control $s$ and set
$$
 E=M(s,0),\qquad K=(\neg E\to\psi)\to F,\qquad k=\operatorname{code}(K).
$$
Choose $s$ large enough that $k$ is fresh. Absolutely $F\to K$.
Relatively $E\to\neg K$, and under $\neg E$ we have
$K\leftrightarrow\neg\psi$. The two $s$-possibilities and step 3
admit $k$. The preceding argument for $X_s$ gives stability of $E$
at the probes and at object names. At output $k$, row 0 and source
$s$, we get $E\to[k]E$. For each probe control $t$ the analogous
gate gives $X_t\to[k]X_t$ under $E$, and the implication is stable at
$s$ by ordinary exchange. Discharge $E$ at $s$. Thus both probe
guards persist at $k$.

The old masked atoms are stable at $k$. As for the opposite probe, use
the first gate conclusion under $R,E$ and persistence of $R$ at
$k$. Discharge $E$ at $s$, then $R$ at $t_r$. The exchange
argument on control-stable syntax applies to $k$ too. Consequently every
old formula used below is stable at $k$ by structural induction. Atoms
with column $k$ are stable at the controls and at an unrelated ordinary
or opposite-probe output by the same arguments as before.

1. Under $E,R$, use output $k$, source $z$, row $r$.
   The guards persist through $k,r$, so $\neg K$ holds throughout
   the matrix and $Z$ is relatively false. The first disjunct of
   the reduced matrix gives the cover
   $$
    \langle k\rangle [r](B^*(z,r)\to B^*(k,r)).
   $$
   Discharge $E$ at $s$ and $R$ at $t_r$. The cover is stable
   at both controls, including its occurrence of the new column.
2. Under $\neg E,R,\neg O$, use output $o$, source $k$, row $r$.
   These guards persist through $o,r$. There $K$ and $[o]K$
   both agree with $\neg\psi$ by stability of $\psi$ at $o$.
   The point and matrix therefore give
   $$
   \langle o\rangle\bigl((\psi\to B^*(o,r))\land
   [r]((B^*(o,r)\to\psi)\land
   ((B^*(k,r)\land\psi)\to B^*(o,r)))\bigr).
   $$
   Discharge $\neg E$ at $s$ **before** taking the cover witness.
   For an ordinary output $\neg O$ holds outright. For the opposite
   probe discharge it at $t_o$, then discharge $R$ at $t_r$.
   The conclusion is stable at all these controls, and each remaining
   guard is stable at the control used to remove the preceding one.
3. Apply the second theorem at the first theorem's $k$-witness.
   The boxed cover persists at $o$ by absence and exchange. Compose
   inside the row box. The resulting display with $z$ replacing $k$
   is stable at $k$, so the cover witness can be discharged.

This proves the pointed scheme on masked atoms with both choices of
row. In [MODAL.md](pa141-20261210/predecessor/MODAL.md), use $B^*$ throughout the
equality, representative, copy and set-axiom derivations. Copying into
$u$ uses row $v$, and constructing a representative at $v$ uses
row $u$. Their sources are ordinary. No control name is assigned to an
object variable. The final relative proof of $F$ gives $F\lor F$,
then $F$, then 1 by absolute T. These are fixed propositional and modal
proof templates, with structural descent on the supplied masked formulas
and fresh labels by maxima. They can be used in the primitive recursive
proof printer of [ARITHMETIC.md](pa141-20261210/predecessor/ARITHMETIC.md).
