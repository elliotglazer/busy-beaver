# Ordinary Zermelo inconsistency in 219 working states

[Z219.tm](Z219.tm) is a two-symbol Turing machine with 219 working states and 438 transitions. It starts in state 0 on the blank tape and uses 219 as the halt label. Its SHA-256 is `4d9b74cb77d27b5dd71482c9c21230d17e9a9e46e4e104d42122b196b70a3f0a`.

The claim inherited from the Z222 manuscript is that this machine halts exactly when ordinary first-order Zermelo set theory is inconsistent. The theory includes Infinity, Foundation and full Separation. The set-theoretic interpretation and numerical calibration have a paper-level proof. The executable certificate checks the implementation transfer. The state count gives an upper bound. [Donor statement and proof status](../z-native-k-20261128/README.md) · [Bounded-hull interpretation](../z-native-k-20261128/INTERPRETATION.md)

## Construction

The compiler keeps the donor's 219-operation gate. It rotates the binary decoder trees while preserving their leaf order, then uses a SAT-selected projection to obtain a 221-state table. In that table, redirect all transitions targeting state 35 to state 159 and all targeting state 198 to state 108. Delete the two retired states and renumber the others in their original order. The two substitutions can take different paths within a source instruction. Agreement is checked again at its boundary. [Decoder trees, projection and redirects](certificate.json)

## Reproduction

From this directory run the following command with Python 3. The standard library and the donor sources in this repository suffice.

    python -B verify.py

The checker rebuilds the pinned Z222 donor and checks its numerical formula for distinct and aliased relation labels. It compiles the recorded decoder trees, checks every covered projection transition in the 221-state table, and regenerates the final 219-state table byte for byte.

For each of 4,239 instruction sites, the checker executes the literal table and the raw compiler output. The 9,682 dispatch and return windows include both outcomes of each decrement. At the boundary the head, all 47 tape cells in the window and the projected state agree. The checker also compares all 58 transitions in the register kernel. On blank tape, the complete startup configurations agree at step 44,269 with the head at −121 and 186 occupied cells. Induction over source instructions then transfers the blank execution. A negative control diverts every transition into the halt state and checks that the halt-window comparison rejects the altered machine. [Executable checker](verify.py)

## The two earlier 220-state tables

The 220-state checkpoint used a different rotated decoder tree and a different 221-state SAT palette. Both variants retire control 35.

| Literal table | Redirect in the historical palette | Blank startup steps | SHA-256 |
|---|---|---:|---|
| [Z220 using state 159](Z220-159.tm) | 35 to 159 | 44,269 | `86305054a252f0dbad027d1e999b5211545a7c619bfea757dfd2a7a83bcf5799` |
| [Z220 using state 202](Z220-202.tm) | 35 to 202 | 44,273 | `ae7c8d1243229d0537d118183d9b33140a16fafabe3236a274e10fdec1932d34` |

The same verification command regenerates both 440-row tables and runs the full source, kernel and startup checks on each. It collects every eleven-cell neighborhood centered at control 35 in the dispatch, return and startup traces, including every completion of any unknown bits. Control 35 lies outside the register kernel. There are seven neighborhoods. For each one, both executions reach the same control, head and tape within the recorded local window. The receipts give the step counts on each side. Each window is an integer whose bit zero is the leftmost cell and whose bit five is the scanned cell. [Historical certificate](historical-220.json) · [Local execution checker](rejoin.py) · [All three verification receipts](verification.json)
