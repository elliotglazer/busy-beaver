# SEFA360

The [360-state machine](sefa360.tm) searches a 21-schema equational calculus. Atom 29 supplies the tower function H, with H(0)=1 and H(x+1)=2^H(x). It emits syntax for those equations. No tower evaluation runs on tape.

[Source and literal table checks](source-audit.json) · [Startup and state count](physical.json) · [Dispatch durations](dispatch-durations.json) · [Resource proof](RESOURCES.md) · [Ordinary proof comparison](TRANSFER.md)

The blank startup was replayed for 128,704 moves. All 8,804 source/branch cases passed with arbitrary register data and gap. Two symbolic implementations also agreed on each step of every case. The proposed internal equivalence uses ordinary first-order consistency of EA plus totality of the binary tower, and full literal blank-tape histories. The proof is a paper construction. Its unrestricted-proof transformation is not a fully implemented proof printer. The failed 355-state prototype is recorded in failed-prototype.

For replay use the archived lanes at ../../research-notes/k215-optimization/lanes. From this directory run the following (substitute that path for LANES).

    python -B check-source.py LANES LANES/efa-lean
    python -B check-affine.py LANES
    python -B finish.py LANES
    python -B controls.py

The allocator and source builder are included for inspection. The printed native table and instruction tree are the inputs to the independent replay.
