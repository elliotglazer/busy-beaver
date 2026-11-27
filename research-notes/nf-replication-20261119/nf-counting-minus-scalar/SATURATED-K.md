# Pointwise K and congruence only at q

Replace function congruence by its restriction to the argument q. Replace the K row by

    ((Kx)y)z = xz.

The original nine-row calculus proves the replacement K row by ordinary K and function congruence (using equality symmetry to orient the conclusion). Restricted congruence is an instance of ordinary function congruence. For the converse one may assume only the pointwise K instances with z>0, which matters when this row occupies the final batch slot. Every such instance is extractable by C195SearchWords because z is the coordinate c and a later batch exists.

For any x and v>0 the pointwise K instance with RHS xv, used twice in the Euclidean rule, proves xv=xv. For any x apply extensionality to x,x; the required reflexivity instance has v=h(x,x)>0. This proves x=x without restrictions. The Euclidean rule then gives symmetry and transitivity by the usual repeated instantiations. Ordinary K follows by extensionality on A=(Kx)y and x: the distinguishing witness v=h(A,x) is positive, and the pointwise K law at v supplies the required equality after symmetry.

For each b let T be (BB)(K(Kb)). The ordinary B row at x gives

    Tx = B(Kx)((K(Kb))x) = B(Kx)(Kb).

The second equality uses ordinary K and argument congruence for the fixed function B(Kx); it never applies a varying function to an argument. Restricted function congruence now permits application at q to the preceding equality, using symmetry if required. Applying B again yields

    (Tx)q = ((Kx)(Kq))((Kb)q) = x((Kb)q) = xb.

The middle equality uses pointwise K at the positive argument (Kb)q, which is an odd numerical application code. The last uses ordinary K and argument congruence. Under an arbitrary assumption x=y, argument congruence yields Tx=Ty. Applying restricted congruence at q and the two derived identities yields xb=yb. The original implicational deduction theorem therefore gives the full function-congruence row at arbitrary x,y,b. Ordinary K and the recovered function congruence give even the missing pointwise K instances at z=0. All steps use the original B abstraction row and the original numerical constructors. The earlier four-element counterexample deliberately omitted B.

The numerical emitter for restricted function congruence replaces its two push5 macros by push0, saving 14 primitive leaves. Adding the final argument and application on both sides of K adds 104 leaves, a net increase of 90 from 3,088 to 3,178 sites. saturated.py tried 12 ways to attach the new pairs at existing macro boundaries, validated address restrictions, checked unchanged exterior instructions and checked the local CFGs of all changed macro pieces against old macros. Three passed and produced 200, 201 and 202 states. This equivalence supplies a different presentation of ordinary NF; these layouts do not improve NF189.
