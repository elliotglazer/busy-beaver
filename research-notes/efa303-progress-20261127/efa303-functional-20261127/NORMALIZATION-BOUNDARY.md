# Why the published higher-type lowering does not yet close OC

Status: primary-source audit plus a proved counterexample to an elementary bound for one particular normal-form-printing method. This is not an impossibility result for the exact EFA303 ordinary-consistency comparison.

## Source check

Cook and Urquhart, *Functional Interpretations of Feasibly Constructive Arithmetic*, author-hosted source: https://www.cs.utoronto.ca/~sacook/homepage/cook_urquhart.ps . The downloaded preprint was converted to PDF and inspected locally; preprint printed pages 47--49 contain Definitions 6.13--6.14, Lemma 6.15 and Theorem 6.17. These are journal pages 144--146 in the published version.

Definition 6.14 bases its first-order translation on NF(t). Without the recursor, the translation returns that normal form. Its recursion is justified by decreasing normal-form length. Lemma 6.15 likewise inducts on the normal form of a substituted term. Thus this procedure gives qualitative conservation but cannot simply be cited as an elementary-size proof transformer. The feasible recursion restriction does not remove this normalization step.

The copyrighted source itself is not copied into this packet. This note's concrete family and the accompanying implementation are new explanatory material.

## A fully typed, recursion-free family

Let tau_0 be the base type o, and tau_(i+1)=tau_i -> tau_i, with every arrow type written out in full. Define

    D_i = lambda f:tau_(i+1). lambda x:tau_i. f(f(x)).

It has type tau_(i+2). Let s:o->o be the ordinary successor function symbol, treated as a primitive symbol by lambda normalization. For n>=0 put

    t_n(z) = D_n D_(n-1) ... D_0 s z.

All applications associate to the left. The type of t_n is o, and its only free variable z is base type. It is therefore a zero-order-open term of the precise kind addressed by Definition 6.14. It contains no recursor.

Put H_0=2 and H_(n+1)=2^(H_n). Then its beta-normal form is

    s(s(...s(z)...)), with exactly H_n occurrences of s.

Proof: D_i sends an endomorphism f to its square under composition. Its m-fold iterate sends f to f iterated 2^m times. Starting at the highest D_n and moving down the chain therefore successively replaces the exponent m by 2^m. At the final base type this gives H_n successor applications. The same equations establish the normal form itself because it contains no beta redex, and Church--Rosser gives its uniqueness up to bound-variable names. No numerical arithmetic evaluation of s is used in counting that normal form.

Count one syntax node for each variable, constant, application, lambda and arrow/base-type annotation node. Then the fully annotated input has exactly

    |t_n| = 12*2^n + 6n + 3

nodes, while the normal form has 2H_n+1 nodes. The input-size equation follows because the two annotations of D_i have 2^(i+2)-1 and 2^(i+1)-1 nodes; the four body variable/application nodes plus the outer lambda nodes and chain applications give the stated total. Alternatively the increment from n-1 to n is 6*2^n+6, starting at 15.

For every fixed-height elementary bound in the fully printed input size, H_n eventually exceeds it. Indeed the input is singly exponential in n, whereas H_n has unbounded exponential height n+1. Including explicit variable labels or a numerical code for the input adds only fixed elementary overhead. Thus Definition 6.14's literal normal-form output cannot have a uniform elementary bound in its input code, even in its recursor-free case.

## Concrete checks and limits

normal_form_family.py independently typechecks the family with fully expanded type annotations. For n=0,1,2,3 it directly evaluates higher-order application in the constructor-count algebra, obtaining respectively 2,4,16,65536 successor occurrences. Input sizes are 15,33,63,117. The largest directly checked normal form has 131,073 nodes. Instances n=4 through 10 are typechecked only; their large normal forms are neither produced nor evaluated. A wrong-type application is rejected. These finite checks test the implementation; the preceding symbolic squaring argument proves the family claim.

This example concerns a particular lowering algorithm. In EFA, the successor chain can instead be represented numerically by addition with a short iterated-exponential term. Therefore the example is specifically NOT a lower bound on every first-order representation, every C proof, cut elimination in the EFA303 setting, or refutation transport OC. Nor does it show that these terms necessarily occur in a minimal functional interpretation of an ordinary EFA refutation.

The useful conclusion is narrower: an OC proof cannot insert Cook--Urquhart's full NF-based lowering as an allegedly elementary black box. A replacement must preserve compression, bypass general witness extraction, or establish a special invariant for the actual refutation translations. Any proposed replacement still needs an exact C proof construction with an elementary bound; a short numerical bound expression alone does not provide that construction.
