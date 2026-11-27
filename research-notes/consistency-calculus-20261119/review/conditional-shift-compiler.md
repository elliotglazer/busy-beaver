# Conditional-cache Shift protocol

19 November 2026. This is a paper construction for changed command semantics,
not an accepted literal Turing machine or a state-count improvement. Literal
compilation, unbounded runtime contracts, and blank initialization remain open.
The baseline definitions are the pinned SearchCommands.lean and SearchMacros.lean
in review/zf-emitter-reference, public commit
8419afeb6513c2ec5a14d4cbd0d2ade43d5553b0.

## Changed commands

A store is (t,w,d,h); 0 is the existing truth code and 1 the goal code. Let S
halt if t+h=1. Otherwise S has endpoint

    (if h=0 then t else h, tail(w), d, head(w)).

Empty-stack head and tail are both 0. The old AX and MP computations are
followed by S, including failed MP. This corresponds to removing their shared
return while changing the subsequent top-transfer operation. An old successful
MP produces (v,0::w,v,0), so its new endpoint is (v,w,v,0), or it halts if v=1.
An old failed MP produces (0,w,v,0), so its new endpoint is
(0,tail(w),v,head(w)). AX produces the old gate g, head list
[h1,h2,h3,h4,h5,h6,r,q], and saved top t. Its new endpoint is

    (g,[h2,h3,h4,h5,h6,r,q,t]++w,0,h1).

Here r is rho8Code(a,d',h',oldd), q=allCode(oldd,oldh), and g,h1,...,h6,r
are 0 modulo 4, while q is 2 modulo 4. The consequent of r is itself an
implication code, hence 0 modulo 4 and never 1. These are properties of the
unchanged formula constructors. The extra AX Shift cannot halt since g is
never 1.

Soundness keeps the old proof annotation on top, cache, and stack entries.
S selects either an existing top or an existing cache entry, never their sum.
AX introduces the same justified heads and nonlogical gate. MP has the same
premise test. The guard t+h=1 means exactly that one of the two annotated
entries is goal 1 and the other is truth 0. Therefore finite syntactic
soundness extraction is unchanged, apart from these local cases.

## Uniform stack helpers

Write A for AX(0,0,0). The following words use the new commands throughout:

    N = A; S^7; MP(0)
    P = A; S^6; MP(1); N
    O = N; S
    D = N; N

N maps every incoming (t,w,d,h) to (0,w,0,t). After A;S^7, the store is
(T,[t]++w,0,q), where T is the last nonzero scaffold code encountered, or
zero if all encountered codes were zero. In particular T is 0 modulo 4;
it need not equal r when r=0. The cache q is
2 modulo 4, so MP(0) fails regardless of the top. Its extra S starts with
top=cache=0 and pops the saved t. Thus the asserted N endpoint is exact.

P maps every incoming (t,w,d,h) to (0,[t]++w,0,0). After A;S^6 the cache is r
and the stack is [q,t]++w. The top may retain an earlier head when h6=0.
MP(1) nevertheless fails: its proposed consequent is 1, while r's consequent
is 0 modulo 4. Its extra S gives (0,[t]++w,1,q). Applying N gives the claimed
endpoint. No guard in N or P observes goal 1: the scaffold entries before
the final pop are implication or universal codes, and the final implicit
Shift starts at top=cache=0. The saved arbitrary t is only read after that
guard.

O either halts when t=1 or maps (t,w,d,h) to
(t,tail(w),0,head(w)). For t=0, its final S selects the retained zero top;
for positive t it selects cache t. D maps (t,w,d,h) to (0,w,0,0).
All four words are uniform in arbitrary incoming registers and underlying
stack. An O early halt is permitted by a proof-word completeness invariant.
It is sound whenever the input top has the required derivation annotation.

## Formula suppliers

For a gate with desired nonnegative parameters (a,x,y), use

    D; AX(a,x,y); O^8.

The saved top is zero because D ran first. The eight O operations remove
heads2 through8 and that saved zero, preserving gate g and ending at
(g,w,0,0). The gate cannot cause O to halt since it is never 1.

For any of the eight head occurrences, start at a store with top 0 and the
required parameter registers. AX saves that zero below its heads. If desired
head j has code 0, D supplies it directly. If its code is positive, AX;S^j
selects it exactly. Apply O^(8-j) to remove the remaining stack entries,
ending with the saved zero in cache and the original underlying stack.
For j=8 the last S already pops the saved zero, so no O is required.
No earlier zero head invalidates this argument: it can only retain another
0-modulo-4 scaffold code until the positive desired head is selected.

From normalized top=cache=d=0, a desired old d=u>0 is supplied by P;MP(u).
P saves zero. MP(u) fails since impCode(0,u) is positive, and its extra S
consumes that zero, yielding (0,w,u,0). For u=0 no command is needed.
This replaces the old J(u). The original nonnegative parameter choices for
the restricted rho8 schema can consequently be reused. No broader rho8
schema or stronger calculus is being assumed.

## Modus ponens

Assume Comp(f) either halts or returns (f,w,0,0), uniformly in incoming
registers and an arbitrary preserved underlying stack w. For premise codes
I(a,b) and a, use

    D; P; Comp(I(a,b)); P; Comp(a); P; S; S; MP(b); O.

The first P saves a padding zero. Immediately before the two explicit S
commands the store is (0,[a,I(a,b),0]++w,0,0). Those commands either halt
early on goal a=1 or give (a,[0]++w,0,I(a,b)). This also holds if a=0.
Successful MP(b) either halts on b=1 or gives (b,[0]++w,b,0). O removes
the padding zero and yields (b,w,0,0). Its reset of d is part of O's contract.

## Generalization

After compiling a to (a,w,0,0), execute

    P; (S if i=0, otherwise MP(i)); A; S^8.

P saves a and clears top and cache. If i=0, S gives (0,w,0,a). If i>0,
MP(i) fails at impCode(0,i) versus cache0, and its extra S gives (0,w,i,a).
In either case A's eighth head is allCode(i,a), which is positive. Eight
explicit S commands select it and consume the saved zero, yielding
(allCode(i,a),w,0,0). This reproduces the old GEN rule with the same variable
parameter and no assumption on the contents of w.

## Search and remaining obligations

Induction on finite derivations using these suppliers, MP, and GEN gives
Comp with the stated endpoint-or-halt invariant. Append S to a compiled
goal1 to obtain a halting word. Prefix D when needed: it starts with AX and
works from every incoming store without changing the underlying stack.
The original word encoding and retained-store scheduler proof therefore
apply at the abstract command level. All word constructions and inductions
are available in ZF.

This does not establish that a proposed binary table implements the new
commands. It also does not show that any blank tape reaches a valid initial
frame, nor that compilation saves states. These are separate pending checks.
The ordinary ZF consistency comparison is the unchanged calculus comparison;
there is no replacement of ordinary consistency by a weaker proof predicate.

## Weaker observation variant

The same endpoint compiler works when S halts only if t=0 and h=1. This
weaker guard is a sound goal observation, and otherwise S has exactly the
same conditional-transfer endpoint. N, P, D, and the suppliers never relied
on observing t=1,h=0. O still halts on input top1, because its N first makes
top0,cache1. The MP compiler now reaches (1,[0]++w,1,0) when b=1 instead of
halting inside MP, but its final O then halts. For a compiled goal1, append
O instead of the single S. Premise a=1 is still observed by the second S
in the MP word. This variant may permit a smaller literal branch; it is
kept distinct from the stronger sum=1 observation throughout validation.

Two other sound guards admit the same compiler: cache h=1 alone, or the
selected new top (if h=0 then t else h)=1. Both observe a justified formula.
N and P encounter only non-goal scaffold entries before their final pops;
O again observes any input top1. The MP proof either halts sooner or reaches
its final O, and appending O observes a compiled goal for every listed guard.
These are alternative command specifications, not interchangeable physical
table contracts. Each literal assembly must identify the guard it implements.

## Bounded root checks

check_conditional_shift.py checks the macro identities with adversarial
zero/nonzero scaffold heads, subject to the stated residue and rho-consequent
shape conditions. It covers 256 scaffold families, arbitrary incoming cache
examples, empty/nonempty stacks, zero-valued selected heads, MP conclusions
0 and1, and GEN indices0 andpositive. These checks supplement the algebra
above. They do not establish actual AX emission or physical runtime behavior.
