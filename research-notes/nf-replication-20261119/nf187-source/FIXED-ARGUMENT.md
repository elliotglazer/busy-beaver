# General application congruence from one fixed argument

In the ordinary NF192 numerical calculus let q=0, write juxtaposition for application associated to the left, and write Kx for witness(x,x). Replace row3 and row4 with

    (a = c) → (c q = a q)
    ((K b) a) v = b v .

Keep the logical schema, both tester rows, argument congruence, abstraction, Euclidean equality, extensionality and MP. The new rows hold in the original calculus by specializing function congruence to q, and by applying function congruence to the original K equation. Conversely the following derivation already works if the saturated K row is available only for positive numerical v. All equalities below are formulas about numerical codes. In particular every application is odd and every witness is at least 2.

For any x and positive v the saturated K row provides U=x v, where U=((K x)a)v. The Euclidean row instantiated twice with this fact gives x v=x v. For arbitrary t apply extensionality to t,t. Its premise is reflexivity of t witness(t,t), whose argument is positive. This yields unrestricted reflexivity. With reflexivity, the Euclidean row proves symmetry and transitivity. These derivations also work with assumptions, which can be discharged using the original implicational deduction theorem.

For arbitrary b,a put A=(K b)a and w=witness(A,b). Saturated K yields A w=b w. Symmetry and extensionality yield A=b. This is unrestricted ordinary K.

For any b define the term T_b=(B B)(K(K b)). Instantiating the unchanged abstraction equation and then applying argument congruence to (K(K b))x=K b gives

    T_b x = (B (K x)) ((K(K b)) x) = (B (K x)) (K b).

Specialize the fixed-argument congruence to this equality, using symmetry to orient it. Abstraction at q, saturation at the positive application (K b)q, and argument congruence for x then give

    (T_b x)q = (((B (K x)) (K b)) q)
             = ((K x)(K q)) ((K b)q)
             = x ((K b)q) = x b.

Under an assumption x=y use argument congruence for T_b followed by fixed-argument congruence to get (T_b x)q=(T_b y)q. The displayed identity and symmetry/transitivity yield x b=y b. Discharge the assumption to obtain unrestricted function-position congruence. The omitted saturated K instance at v=q follows by applying fixed-argument congruence to ordinary K.

Thus both presentations prove the same numerical conclusions. If the saturated K row stays last in the Counting-style dispatcher, every positive-c instance is available by appending c further batches. If the binary fixed-argument congruence stays last instead, assign its two operands to a,b, and recover its instances from an earlier batch as in the old last-K proof. Both placements preserve all original conclusions. Exact source and literal costs require a particular layout.
