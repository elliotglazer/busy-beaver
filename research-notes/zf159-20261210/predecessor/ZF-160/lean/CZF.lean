import CForce
import Cryptids.Zf173.CGB2Iso
import Cryptids.Semantics.Zf173.ZFToCGB2Final

namespace ChimeCmd.Canon
open ConjectureMachines ConjectureMachines.Zf173 ConjectureMachines.Zf173.Logic

theorem ofZF (h : ZFInconsistent) : Proof raw 1 :=
  ofOriginal (CGB2Iso.cGB2Inconsistent_iff.mpr (cgb2Inconsistent_of_zfInconsistent h))

theorem commandsOfZF (h : ZFInconsistent) : Stops raw 0 4 cold :=
  exact_command.mpr (ofZF h)

#print axioms ofZF
#print axioms commandsOfZF
end ChimeCmd.Canon
