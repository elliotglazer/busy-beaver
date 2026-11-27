# ZF192 decoder and initialization experiments

The target is a blank-tape binary machine with at most 191 working states whose nonhalting is equivalent to ordinary Con(ZF) in ZF. I found no such machine in this experiment.

The input is the ZF192 table and source.json at jamesyc/BusyBeaver commit 88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc. Run `node check.mjs PATH_TO_ZF192_DATA`.

## Source invariant

Interpret each register by a subset of {0,1,2,3,4+}. The abstract store is their product. Join at a control site uses componentwise union. Increment maps 4+ to 4+. Positive decrement maps 4+ to {3,4+}. The zero branch restricts the register to {0}. Starting at site 22 with store (2,0,0,0,0,0,0,0,0), a finite worklist computes an inductive invariant. Induction on execution length proves containment in ZF under its ordinary interpretation of register values. On every visit to site 7, register 6 is zero. On every visit to site 3657, register 1 is zero. Sites 8 and 3658 are unreachable. The first contains a jump and the second an increment. The graph supplied to the fixed-point analysis includes the published fusion edits.

## Decoder and boot searches

I rebuilt all 7,718 finite window cases from the pinned data. Every possible replacement write, move and destination for each eligible decoder row was screened on original visits. The destination test permits at most 160 additional transitions. There are 554 candidates that differ from the original transition and pass this one-visit screen. Reapplying the change on every visit leaves 218 single-row variants. This checks local paths only. A variant can change the blank initializer.

I tried using these independently admissible rows to eliminate the dedicated blank entry state. The new entry could be any state from 1 through 191. Each proposed table can choose at most seven substitutions, with a consistent assignment whenever a row recurs. The search stops when a configuration repeats up to translation, the support leaves the bounded head-relative tape window, or the step budget expires. The target set contains the original initializer configurations before its support first leaves that window. No explored trace joined this target. The node counts for one through seven substitutions were 27,449, 75,360, 173,367, 511,777, 1,620,749, 4,831,156 and 11,009,933. The first five searches allowed depth 70 and the last two depth 110. The search leaves open alternative initializers, other row replacements and changes to the source protocol.

There is also a local obstruction to shortening the return marker by changing its length from six to five. Every visited state-136 backward scan sees an even run. The observed lengths are 0, 2, 4 and 6 with 24,634, 10,842, 394 and 4,681 visits respectively. On the normal forward scan, state 128 examines every second cell. Simply shortening the marker by one can therefore cause the scanner to step past its end. None of these checks changes the state bound for the requested internal equivalence.
