# Rejected 206-state candidates

Neither table in this list meets the requested goal.

- source-restricted206.tm, SHA256 c9aebaf8dca7a3360e5725f81d95e01857d33b553c301c20af37b59094f230cc: native ZF209-label state13 merged into37. Canonical source-decoder cases pass, but startup reads both branches and fails to reach the baseline initial full frame. Rejected.
- contextual206.tm, SHA256 cb047c731754928f92b5d85134b725c3f340d21b18ede58d42b8f978eabf81c1: native ZF209-label state102 merged into55. Every canonical first decoder exit and the exact58,616-step startup pass. Full symbolic source replay fails at source site43, inc8, path10010110. This primitive re-enters the decoder on a modified tape, and the replacement then corrupts the intended operation. Rejected. See contextual-full-runtime.json.

A validation limited to source-boundary decoder inputs is insufficient. Full source-primitive replay or coverage of every interior decoder entrance is required. The strengthened search uses the latter coverage and has not found an accepted206-state table.
