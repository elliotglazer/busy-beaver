import MFinal
import JNight
import Cryptids.Semantics.Zf.Soundness

namespace Chime161
open ConjectureMachines
open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.Zf173
open ZfcIndependentTm.Sigma1

theorem shape : machine.bundle.states = 161 := rfl

theorem internal (M : Type) [PAStructure M] [PAModel M] :
    mHalts M machine ↔ MZFInconsistent M :=
  (evaluated M).trans Mid.semantic

theorem calibrated : PAProvable ((paHalts machine).iff paZFInconsistent) :=
  Mid.calibrate machine cold Mid.concrete

theorem exact_result : Halts machine ↔ ZFInconsistent := by
  have e := paProvable_sound_nat _ calibrated (fun _ => 0)
  simp only [PAFormula.Holds,paHalts_holds_iff_halts,paZFInconsistent_holds_iff_zfInconsistent] at e
  exact ⟨e.1,e.2⟩

theorem never : ¬ Halts machine :=
  fun h => ConjectureMachines.Semantics.Zf.not_zfInconsistent (exact_result.mp h)

#check machine
#check internal
#check calibrated
#check exact_result
#check never
#print axioms shape
#print axioms internal
#print axioms calibrated
#print axioms exact_result
#print axioms never
end Chime161
