import CCan
import CEmbed
import CWord

namespace ChimeCmd.Canon
open ConjectureMachines.Zf173.CGB2Calc

theorem ofOriginal (h : CGB2Inconsistent) : Proof raw 1 := by
  apply valid
  intro w
  exact False.elim (ChimeTags.noOldRefutation canonical w h)

theorem forced (h : CGB2Inconsistent) : Stops raw 0 4 cold :=
  exact_command.mpr (ofOriginal h)

#print axioms ofOriginal
#print axioms forced
end ChimeCmd.Canon
