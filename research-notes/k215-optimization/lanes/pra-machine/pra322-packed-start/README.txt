PRA322 research candidate

machine.tm is a literal binary Turing machine with 322 working states, 644
transitions, start state0, blank symbol0, moves L/R, and halt target322.
SHA256 a7d69c4eeb9eaa534a9f778bb9b7011695b998c55f2ddd6dba07345815c04e5a.

It searches for a contradiction in the finite twelve-template Horn presentation
of primitive recursive function arithmetic documented in ../../../research/pra-machine.txt.
The intended theorem is halting iff ordinary PRA has a finite refutation.
The mathematical presentation comparison is written research, not a new kernel
certificate. Do not describe this machine as formally verified in Lean/Rocq/MM0.

The 271-state source runtime is retained, except for native transition46/0,
which no source primitive interface or register-file box contract can use.
It now supplies the first initializer step. A five-bit countdown constructs a
64-cell blank control gap by extending two cells per iteration. The counter is
erased, the fixed unary register file is written, and existing runtime helper1
returns to the exact decoder frame. Three pairs of initializer states share
opposite read-symbol transitions. This leaves51 added states.

The complete blank initialization takes2712 steps. Its full tape and head equal
the intended frame, with physical registers [0,0,0,0,0,0,2,0,0,1] and logical
registers [2,0,0,0,0,0,0,0,0]. The symbolic runtime check on this exact table
passes all5115 source primitive interfaces, including arbitrary register values
and both outcomes of decrement. All native register-file contract rows match.
The dense/native table correspondence, hashes, full startup, and a deliberately
broken final direction are checked by audit_pra322.py.

Relevant parent-directory scripts:
 counter_initializer_block.py  constructs the327-state unshared intermediate
 pack_initializer.py            reuses helper1 and packs initializer transitions
 check_pra_complete_runtime64.py checks the5115 symbolic interfaces
 audit_pra322.py                 audits the final literal artifact

The364-state reference is preserved in pra364-explicit-start. The328-state
counter baseline is also preserved in pra328-counter-start.

