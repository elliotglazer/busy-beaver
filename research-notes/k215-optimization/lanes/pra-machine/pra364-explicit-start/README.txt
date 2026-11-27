PRA364 research candidate, 2026-11-12

machine.tm: 364 working states, two symbols, start0, halt364, blank0, movesL/R.
SHA256:931dbb160d86620aaa3adf1860a07782df19ed410b61d7e750a8bbb3b43a648b.

This machine enumerates finite proofs in a twelve-template ground Horn
presentation of primitive recursive arithmetic. The mathematical comparison with
standard PRA is written in ../../../research/pra-machine.txt, relative to this
folder's project tree. It is not a trivial nonhalting loop.

The source uses C0's axiom/modus-ponens proof-search architecture, with an arithmetic
function algebra in place of C0. The literal backend uses the PA196 runtime.
The twelve templates need no variable substitution or general propositional axiom.

Evidence: all5115symbolic primitive interfaces pass; a separate93-state blank
initializer reaches the complete canonical frame in178steps. audit.json also
checks native/dense conjugacy and a negative initializer control.

Status: research candidate, not a new kernel-verified theorem or record claim.
The written PRA equivalence and candidate-specific machine calibration still need
formalization. Ninety-three states are deliberately simple startup overhead.

Recheck the final artifact from the parent folder:
 python audit_pra364.py

The full research note is at:
 C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/research/pra-machine.txt

