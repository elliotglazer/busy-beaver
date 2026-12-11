import MBi
import MFields
noncomputable section
namespace Mid
open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ZfcIndependentTm.Sigma1
open NightPA
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M
local notation "I" => cIA A
local notation "Q" => cQA A
local notation "E" => cEA A
local notation "L" => cMA A
variable {P : PAM M → Prop} (r : Rules P)
set_option maxHeartbeats 1500000
open OpenNight
include r
theorem seeds (a b n : A) (ga : Good a) (gb : Good b) (gn : Good n)
    (ab : a ≠ b) (an : a ≠ n) (bn : b ≠ n) (w : World P) :
    ∃ s : World P, inc a b s ∧ ¬inc a n s := by
  obtain ⟨c,ca,cb,_,_,ec⟩ := pad r (botCode 0) a b n n
  obtain ⟨v,_,_,ro,hv,_⟩ := packed r ca ca w
  have nv : off c v := fun h => (bot r v _).mp ((ec v).mp h)
  obtain ⟨t,_,_,mt⟩ := hv v (relSymm r ro) nv
  obtain ⟨u,ru,eu⟩ := copy r c b t
  have mu := (transfer r ca.symm ab eu).1 ((vm r ab.symm cb.symm ru gb).mp mt)
  obtain ⟨s,rs,_,rg,_,hs,_⟩ := packed r an.symm an.symm u
  refine ⟨s,(vm r an.symm bn.symm rs gn).mp mu,?_⟩
  intro ms
  obtain ⟨z,_,nz,_⟩ := hs s (relSymm r rg) ms
  exact nz (good r gn z)

theorem markerAt (w : World P) : ∃ v : World P, Mark v := by
  exact seeds r _ _ _ (goodT 0) (goodT 1) (goodT 2)
    (fun h => SPA.Recode.pne01' (T_inj h)) (fun h => SPA.Recode.pne02' (T_inj h))
    (fun h => SPA.Recode.pne12' (T_inj h)) w

#print axioms markerAt
end Mid
