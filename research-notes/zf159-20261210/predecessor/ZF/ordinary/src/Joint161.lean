import Proof161
import ZSetReverse
open ConjectureMachines ConjectureMachines.Zf173.Logic
namespace Joint161
theorem linked (em : OrdinaryReview.EM) :
    Halts Chime161.machine ↔ ND Hier.ZFSentence [] .bot :=
  Chime161.exact_result.trans (Hier.ordinaryRefutation_iff_numerical em).symm
theorem combined (em : OrdinaryReview.EM) :
    PAProvable ((paHalts Chime161.machine).iff paZFInconsistent) ∧
    (Halts Chime161.machine ↔ ND Hier.ZFSentence [] .bot) :=
  ⟨Chime161.calibrated, linked em⟩
#print axioms Chime161.calibrated
#print axioms Hier.ordinaryRefutation_iff_numerical
#print axioms linked
#print axioms combined
end Joint161
