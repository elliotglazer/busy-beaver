# Independent proof checks

The full local replay using the released script exited **0**. The standalone and solution statement exports matched on **24,434 records**. Nanoda 0.4.19 printed exactly the three permitted axioms and checked both theorem proofs and their dependencies:

```text
24434 identical records after resolving names and omitting bound-variable names.
axiom propext {a b : Prop} : Iff a b → Eq a b

axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Eq (Quot.mk r a) (Quot.mk r b)

axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α

Checked 25462 declarations with no errors
```

## Earlier run

Both theorem names in the upstream comparator manifest were passed together to leanexport 3.1.0. On the resulting proof export, the local nanoda 0.4.19 run produced the following output.

```text
24434 identical records after resolving names and omitting bound-variable names.
Checked 25462 declarations with no typechecker errors, 1 pretty printer errors: [
    "Unable to print axioms",
]
```

The first line is the separate comparison of the definitions used in the theorem statements. The last diagnostic concerns printing the axioms after type checking. The original invocation specified an axiom allowlist and enabled hard rejection of other axioms, but omitted the printer's output destination. The wrapper consequently returned a nonzero status. With stdout configured, a local control export checked 595 declarations, printed its axiom and exited successfully. The released [replay script](kernel-replay.sh) sets this destination and requires a clean message for the full 25,462-declaration export.

The upstream comparator checked the complete solution in its own environment. Its [mechanical report excerpt](upstream-preflight-excerpt.json) records acceptance by the Lean default kernel and nanoda, successful con-ron verification and no errors. The [local Lean receipt](lean-receipt.txt) lists the axioms of each audited declaration. These formal checks apply to the two upstream ZF theorems. The [numerical theorem for ZF, ZFC and NBG](paper.md) has a paper proof.
