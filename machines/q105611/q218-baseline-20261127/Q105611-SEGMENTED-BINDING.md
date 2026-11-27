# Canonical-cut convention for the Q105611 packet

The definitive production notation in this packet is V for the literal virgin blank configuration and L(k) for the loaded canonical configuration of candidate k, including k=0. The fixed prefix V -> L(0) has 8683 genuine moves. Every candidate phase L(k) -> halt or L(k+1) has positive duration and the polynomial bound in Q-ORDINARY-SEARCH-PROOF-v1.md.

The frozen v1 phase proof instead calls the virgin start A(0), calls L(k) by A(k) for positive k, and merges the fixed prefix with the rejecting candidate-zero phase. Its physical invariant and bound are unchanged. This is only a choice of cutpoints in a segmented diagram.

The production constructor uses the separate prefix. From a least refutation mu it prints mu+2 blocks: the fixed prefix followed by the mu+1 candidate phases. In the merged convention, the first two block lengths [I,ell_0] become [I+ell_0], with I=8683. Within that first block, u<=I selects prefix row u; u>I selects candidate-zero row u-I. Later block j selects the old block j+1. Increasing the local bound from S to I+S and adding fixed-width comparison/addition/subtraction circuits costs polynomial size. Splitting the constructed first block at I reverses this operation. At the join both row names denote the identical full physical configuration L(0); no stutter or skipped transition is introduced.

This equivalence is needed only for the two explicitly constructed forward diagrams. The reverse proof handles arbitrary supplied cuts by locating the last exact L(k), after comparing the fixed initializer across whatever cuts were supplied. It never assumes that arbitrary submitted blocks align with a candidate.

The source table and metadata are exactly the frozen 105611-state files. For the packet's final theorem, use PRODUCTION-Q-SEGMENTED-BINDING.md and its separate-prefix convention. The earlier combined-zero convention is retained as historical proof text with this explicit identification.
